//! Read the current compiler, base Report and its paired compiler exactly
//! once per lane. Only the index has a 128 MiB limit. A shard can point to a
//! much older physical Release, which is consulted only on a cache miss.
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (
    reference@.len() == "refs/tags/".spec_bytes().len() + tag@.len()
    && reference@.subrange(0, "refs/tags/".spec_bytes().len() as int) == "refs/tags/".spec_bytes()
    && reference@.subrange("refs/tags/".spec_bytes().len() as int, reference@.len() as int) == tag@
    && kind@ == "commit".spec_bytes() && sha@ == source@
)))]
fn owner_ref(tag: &[u8], source: &[u8], reference: &[u8], kind: &[u8], sha: &[u8]) -> bool {
    use crate::publication_policy::{equal_bytes, joined};
    joined(reference, "refs/tags/".as_bytes(), tag)
        && equal_bytes(kind, "commit".as_bytes())
        && equal_bytes(sha, source)
}

// @actions/cache 5.3.0 permits reads in "write" and unrecognized modes.
// Disabling a module lookup must leave its pinned Release available.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (flag@ == "1".spec_bytes() &&
        mode@ != "none".spec_bytes() && mode@ != "write-only".spec_bytes()),
))]
fn module_reads(flag: &[u8], mode: &[u8]) -> bool {
    use crate::publication_policy::equal_bytes;
    equal_bytes(flag, "1".as_bytes())
        && !equal_bytes(mode, "none".as_bytes())
        && !equal_bytes(mode, "write-only".as_bytes())
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (flag@ == "1".spec_bytes() &&
        mode@ != "none".spec_bytes() && mode@ != "read".spec_bytes()),
))]
fn module_writes(flag: &[u8], mode: &[u8]) -> bool {
    use crate::publication_policy::equal_bytes;
    equal_bytes(flag, "1".as_bytes())
        && !equal_bytes(mode, "none".as_bytes())
        && !equal_bytes(mode, "read".as_bytes())
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (uploaded && valid && size > 0 && (!index || size <= 134217728)),
))]
fn complete(index: bool, uploaded: bool, valid: bool, size: u64) -> bool {
    uploaded && valid && size > 0 && (!index || size <= 128 * 1024 * 1024)
}

pub(super) enum OwnerDeleteError<E> {
    InvalidId,
    Status(u16),
    Transport(E),
}

// Only the selected asset ID can be sent, and the sender can be called once.
// A lost response leaves the outcome unknown. Only HTTP 204 confirms deletion.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires id > 0 ==> send.requires((id,)),
    ensures match result {
        Ok(()) => id > 0 && send.ensures((id,), Ok::<u16, E>(204u16)),
        Err(OwnerDeleteError::<E>::InvalidId) => id == 0,
        Err(OwnerDeleteError::<E>::Status(code)) => id > 0 && code != 204
            && send.ensures((id,), Ok::<u16, E>(code)),
        Err(OwnerDeleteError::<E>::Transport(error)) => id > 0
            && send.ensures((id,), Err::<u16, E>(error)),
    },
))]
pub(super) fn delete_owner_once<E>(
    id: u64,
    send: impl FnOnce(u64) -> Result<u16, E>,
) -> Result<(), OwnerDeleteError<E>> {
    if id == 0 {
        return Err(OwnerDeleteError::<E>::InvalidId);
    }
    match send(id) {
        Ok(204) => Ok(()),
        Ok(code) => Err(OwnerDeleteError::<E>::Status(code)),
        Err(error) => Err(OwnerDeleteError::<E>::Transport(error)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires release.requires(()),
    ensures
        hit ==> res is Ok,
        !hit ==> release.ensures((), res),
))]
fn resolve<E>(hit: bool, release: impl FnOnce() -> Result<(), E>) -> Result<(), E> {
    if hit {
        return Ok(());
    }
    release()
}

// Release and tag reads consume HTTP bodies. Protected tips and rolling
// markers retain the recoverable command-line metadata contract.
#[cfg_attr(verus_keep_ghost, verus_spec(framed => ensures
    framed == (worker && (release || tag || ((compiler || reuse) && volumes))),
))]
fn worker_catalog(
    worker: bool,
    release: bool,
    tag: bool,
    compiler: bool,
    reuse: bool,
    volumes: bool,
) -> bool {
    worker && (release || tag || ((compiler || reuse) && volumes))
}

// Both cache extraction and Release verification consume the worker budget.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == !(worker && expired),
))]
fn verified_in_budget(worker: bool, expired: bool) -> bool {
    !worker || !expired
}

enum ProbeError<E> {
    Read(E),
    Conflict,
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn reconciled<E, F: Fn(usize) -> Result<Option<Vec<u8>>, E>>(
        read: F, i: usize, prior: Option<Vec<u8>>, current: Option<Vec<u8>>,
    ) -> bool {
        (read.ensures((i,), Ok(None)) && current == prior)
        || (exists|digest: Vec<u8>| #[trigger] read.ensures((i,), Ok(Some(digest)))
            && match prior {
                None => current == Some(digest),
                Some(first) => current == prior && first@ == digest@,
            })
    }
}

// One observation per missing group in this volume. Keep the first
// digest across volumes. On failure the prefix is consistent and no
// digest at or after the failing position has been committed.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires forall|i: usize| i < old(seen).len() ==> #[trigger] read.requires((i,)),
    ensures
        seen.len() == old(seen).len(),
        match result {
            Ok(()) => forall|j: usize| j < seen.len() ==>
                #[trigger] reconciled(read,j,old(seen)@[j as int],seen@[j as int]),
            Err((i, reason)) => {
                i < seen.len()
                && (forall|j: usize| j < i ==>
                    #[trigger] reconciled(read,j,old(seen)@[j as int],seen@[j as int]))
                && (forall|j: int| i <= j < seen.len() ==>
                    #[trigger] seen@[j] == old(seen)@[j])
                && match reason {
                    ProbeError::Read(e) => read.ensures((i,), Err(e)),
                    ProbeError::Conflict => old(seen)@[i as int] is Some &&
                        exists|digest: Vec<u8>| #[trigger] read.ensures((i,), Ok(Some(digest)))
                            && (old(seen)@[i as int]->Some_0)@ != digest@,
                }
            }
        },
))]
fn scan<E>(
    seen: &mut Vec<Option<Vec<u8>>>,
    read: impl Fn(usize) -> Result<Option<Vec<u8>>, E>,
) -> Result<(), (usize, ProbeError<E>)> {
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= seen.len() == old(seen).len(),
            forall|j: usize| j < seen.len() ==> #[trigger] read.requires((j,)),
            forall|j: usize| j < i ==>
                #[trigger] reconciled(read,j,old(seen)@[j as int],seen@[j as int]),
            forall|j: int| i <= j < seen.len() ==> #[trigger] seen@[j] == old(seen)@[j],
        decreases seen.len() - i,
    ))]
    while i < seen.len() {
        match read(i) {
            Err(e) => return Err((i, ProbeError::Read(e))),
            Ok(None) => (),
            Ok(Some(digest)) => match &seen[i] {
                Some(first) => {
                    if !crate::publication_policy::equal_bytes(first, &digest) {
                        return Err((i, ProbeError::Conflict));
                    }
                }
                None => seen[i] = Some(digest),
            },
        }
        i += 1;
    }
    Ok(())
}
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (2 <= part < 10000000),
))]
fn report_volume(part: u64) -> bool {
    2 <= part && part < 10_000_000
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{outstanding, Checkpoints, Publications, Reader};
#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{version_source, Catalog};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::super::{
        owner_release::OwnerStore,
        release::{Asset, CompilerTransport},
        sdk::{self, Compression},
        transport::{Failure, Http, Remote, REPORT_RELEASE_REPO},
    };
    use crate::{
        asset_policy::segment, operation_budget, policy, publication_policy::addressed_tag,
        unique_json,
    };
    use serde_json::{json, Value};
    use sha2::{Digest, Sha256};
    use std::{
        collections::{BTreeSet, HashMap, HashSet},
        env, fs,
        io::{Read, Seek},
        process::Command,
        sync::Arc,
        thread,
        time::{Duration, Instant},
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const PREFIX: &str = "lean-modules-";
    use crate::publication_policy::REPORT_OWNERS_ASSET as OWNER_LAYOUT;

    pub(crate) trait Publications {
        fn index(&mut self, tag: &str, compiler: bool) -> Result<Value>;
        fn shard(
            &mut self,
            combined: bool,
            version: &str,
            asset: &str,
            key: &str,
            sha: &str,
            size: u64,
            dest: &fs::File,
        ) -> Result<()>;
    }

    struct Entry {
        id: u64,
        size: u64,
        sha: String,
    }

    fn entry(row: &Value, index: bool) -> Result<Entry> {
        let size = row["size"].as_u64().unwrap_or_default();
        let digest = row["digest"]
            .as_str()
            .and_then(|s| s.strip_prefix("sha256:"))
            .unwrap_or_default();
        if !super::complete(
            index,
            row["state"] == "uploaded",
            policy::report_digest(digest.as_bytes()),
            size,
        ) {
            return Err("incomplete Release asset".into());
        }
        Ok(Entry {
            id: row["id"]
                .as_u64()
                .filter(|&i| i > 0)
                .ok_or("missing Release asset id")?,
            size,
            sha: digest.to_owned(),
        })
    }

    pub(crate) fn version_source(tag: &str, report: bool, parts: bool) -> Result<&str> {
        let main = match tag.split_once("-part-") {
            Some((v, part))
                if parts
                    && !part.starts_with('0')
                    && part.bytes().all(|b| b.is_ascii_digit())
                    && (part.len() > 1 || part > "1") =>
            {
                v
            }
            Some(_) => return Err("invalid module Release part".into()),
            None => tag,
        };
        let source = main
            .strip_prefix(PREFIX)
            .and_then(|s| s.get(..40))
            .ok_or("invalid module Release tag")?;
        if !addressed_tag(main.as_bytes(), source.as_bytes(), report) {
            return Err("invalid module Release tag".into());
        }
        Ok(source)
    }

    fn historical_catalog(source: &str, tag: &str) -> bool {
        version_source(tag, false, true).is_ok_and(|owner| {
            super::super::warm_session::historical(source.as_bytes(), owner.as_bytes())
        })
    }

    pub(crate) type Catalog = Arc<HashMap<String, Value>>;

    pub(crate) trait Checkpoints {
        fn volumes(&self, version: &str) -> Result<Value>;
        fn fresh(&mut self, version: &str) -> Result<Option<Catalog>>;
        fn header(&self, tag: &str, name: &str, row: &Value, sha: &str) -> Result<[u8; 75]>;
    }

    fn candidates(version: &str, refs: Value) -> Result<Vec<String>> {
        let prefix = format!("refs/tags/{version}-part-");
        let mut tags = vec![version.to_owned()];
        let mut seen = HashSet::new();
        for row in refs.as_array().ok_or("invalid module Release refs")? {
            let reference = row["ref"].as_str().ok_or("missing module Release ref")?;
            let Some(suffix) = reference.strip_prefix(&prefix) else {
                continue;
            };
            if suffix.starts_with('0') || !suffix.bytes().all(|b| b.is_ascii_digit()) {
                continue;
            }
            if suffix.parse().is_ok_and(super::report_volume) && seen.insert(suffix) {
                tags.push(format!("{version}-part-{suffix}"));
            }
        }
        Ok(tags)
    }

    fn checkpoint<'a>(
        remote: &impl Checkpoints,
        tag: &str,
        name: &str,
        row: &'a Value,
        fingerprint: &str,
    ) -> Result<Option<&'a str>> {
        checkpoint_with(row, fingerprint, |sha| remote.header(tag, name, row, sha))
    }

    fn checkpoint_with<'a>(
        row: &'a Value,
        fingerprint: &str,
        read: impl FnOnce(&str) -> Result<[u8; 75]>,
    ) -> Result<Option<&'a str>> {
        let raw = row["digest"].as_str().unwrap_or_default();
        let sha = raw.strip_prefix("sha256:").unwrap_or(raw);
        let size = row["size"].as_u64().unwrap_or_default();
        if !super::complete(
            false,
            row["state"] == "uploaded",
            policy::report_digest(sha.as_bytes()),
            size,
        ) {
            return Ok(None);
        }
        let matches = match row["label"].as_str().filter(|l| !l.is_empty()) {
            Some(label) => label == fingerprint,
            None if size < 75 => false,
            None => policy::report_header(&read(sha)?, fingerprint.as_bytes()),
        };
        Ok(matches.then_some(sha))
    }

    // All missing groups remain candidates on every volume, including
    // groups found earlier and groups assigned to another lane.
    pub(crate) fn outstanding<'a>(
        remote: &mut impl Checkpoints,
        version: &str,
        missing: &[(&'a str, &str, &str)],
    ) -> Result<BTreeSet<&'a str>> {
        version_source(version, true, false)?;
        if missing.is_empty() {
            return Ok(BTreeSet::new());
        }
        let mut found = vec![None; missing.len()];
        for tag in candidates(version, remote.volumes(version)?)? {
            let Some(catalog) = remote.fresh(&tag)? else {
                continue;
            };
            let read = |i: usize| -> Result<Option<Vec<u8>>> {
                let (_, name, fingerprint) = missing[i];
                let Some(row) = catalog.get(name) else {
                    return Ok(None);
                };
                Ok(checkpoint(remote, &tag, name, row, fingerprint)?
                    .map(|sha| sha.as_bytes().to_vec()))
            };
            match super::scan(&mut found, read) {
                Ok(()) => (),
                Err((_, super::ProbeError::Read(e))) => return Err(e),
                Err((i, super::ProbeError::Conflict)) => {
                    return Err(
                        format!("conflicting partials for module shard: {}", missing[i].0).into(),
                    );
                }
            }
        }
        Ok(missing
            .iter()
            .zip(found)
            .filter_map(|(row, digest)| digest.is_none().then_some(row.0))
            .collect())
    }

    pub(crate) struct Reader {
        http: Http,
        compiler: Option<CompilerTransport>,
        trace_tag_retries: bool,
        repo: String,
        credential: String,
        deadline: Instant,
        codec: Option<Compression>,
        catalogs: HashMap<String, Catalog>,
        release_ids: HashMap<String, u64>,
        absent: HashSet<String>,
        refused_parts: HashSet<String>,
        reuse: bool,
        checked_layout: Option<u64>,
        legacy: Option<((u64, u64, String), Value)>,
    }

    fn release_rows(mut page: Value, tag: &str, compiler: bool) -> Result<(Vec<Value>, bool)> {
        let regular = page["prerelease"] == false;
        if page["tag_name"] != tag || page["draft"] != false || (compiler && !regular) {
            return Err("unexpected module Release".into());
        }
        let Value::Array(rows) = page["assets"].take() else {
            return Err("missing Release assets".into());
        };
        Ok((rows, regular))
    }

    fn decode_catalog(page: Value, tag: &str, compiler: bool) -> Result<(Catalog, bool)> {
        let (rows, regular) = release_rows(page, tag, compiler)?;
        let mut assets = HashMap::new();
        for row in rows {
            let name = row["name"].as_str().ok_or("invalid Release asset")?;
            if assets.insert(name.to_owned(), row).is_some() {
                return Err("duplicate Release asset".into());
            }
        }
        Ok((Arc::new(assets), regular))
    }

    fn listing_path(units: bool, page: u64) -> String {
        let prefix = crate::report_inventory::native::Domain::new(units).prefix;
        format!("actions/caches?ref=refs%2Fheads%2Fdev&key={prefix}&sort=created_at&direction=desc&per_page=100&page={page}")
    }

    fn tag_retry(path: &str, delay: Duration, error: &Failure) -> String {
        let reason = error.status.map_or_else(
            || "RemoteDisconnected".to_owned(),
            |status| format!("HTTP {status}"),
        );
        format!(
            "Retrying GET {path} in {}s after {reason}.",
            delay.as_secs()
        )
    }

    // The transport owns quota retries. Only Release tags and backfill
    // listings get an additional retry schedule for transient failures.
    fn metadata(
        retry: bool,
        mut get: impl FnMut() -> std::result::Result<Value, Failure>,
        remaining: impl Fn() -> Duration,
        mut wait: impl FnMut(Duration, &Failure),
    ) -> std::result::Result<Value, Failure> {
        let mut attempt = 0;
        loop {
            let error = match get() {
                Ok(v) => return Ok(v),
                Err(e) => e,
            };
            if !retry {
                return Err(error);
            }
            let Some(delay) = error.retry_catalog(attempt) else {
                return Err(error);
            };
            if delay >= remaining() {
                return Err(error);
            }
            wait(delay, &error);
            attempt += 1;
        }
    }

    fn normalized(mode: &str) -> String {
        // Match JS trim(): BOM is whitespace, NEXT LINE is not. Both
        // recognized exclusions are ASCII. The module flag is literal.
        mode.trim_matches(|c: char| c == '\u{feff}' || (c != '\u{85}' && c.is_whitespace()))
            .to_ascii_lowercase()
    }
    fn cache_enabled(flag: &str, mode: &str) -> bool {
        super::module_reads(flag.as_bytes(), normalized(mode).as_bytes())
    }

    fn compression(deadline: Instant) -> Compression {
        // Same method choice as @actions/cache getCompressionMethod.
        let has_zstd = operation_budget::output_until(
            Command::new("zstd").args(["--quiet", "--version"]),
            deadline,
        )
        .is_ok_and(|o| {
            o.stdout
                .iter()
                .chain(&o.stderr)
                .any(|b| !b.is_ascii_whitespace())
        });
        if has_zstd {
            Compression::Zstd
        } else {
            Compression::Gzip
        }
    }

    impl Reader {
        pub(crate) fn new() -> Result<Self> {
            let raw = env::var_os("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS");
            let seconds =
                operation_budget::operation_timeout(raw.as_ref().map(|s| s.as_encoded_bytes()))
                    .ok_or("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS must be 1..21600")?;
            let deadline = Instant::now() + Duration::from_secs(seconds.into());
            Self::connect(deadline, true)
        }

        pub(in crate::report_cache) fn for_scoped_compilers() -> Result<Self> {
            let mut reader = Self::new()?;
            reader.http.preserve_resets();
            reader.compiler = Some(CompilerTransport::scoped());
            Ok(reader)
        }

        pub(crate) fn for_backfill() -> Result<Self> {
            let mut reader = Self::new()?;
            reader.trace_tag_retries = true;
            Ok(reader)
        }

        pub(crate) fn for_listing(deadline: Instant) -> Result<Self> {
            Self::connect(deadline, false)
        }

        pub(crate) fn for_physical(deadline: Instant) -> Result<Self> {
            Self::physical(deadline, false, CompilerTransport::default())
        }

        pub(in crate::report_cache) fn physical(
            deadline: Instant,
            probe_codec: bool,
            transport: CompilerTransport,
        ) -> Result<Self> {
            let mut reader = Self::connect(deadline, probe_codec)?;
            reader.require_owner_repository()?;
            reader.http.preserve_resets();
            reader.compiler = Some(transport);
            Ok(reader)
        }

        fn connect(deadline: Instant, probe_codec: bool) -> Result<Self> {
            let repo = match env::var("STRATALINT_CACHE_REPO") {
                Ok(repo) => repo,
                Err(env::VarError::NotPresent) => REPORT_RELEASE_REPO.to_owned(),
                Err(e) => return Err(e.into()),
            };
            if !repo
                .split_once('/')
                .is_some_and(|(a, b)| segment(a) && segment(b))
            {
                return Err("invalid Release repository".into());
            }
            let token = match ["GH_TOKEN", "GITHUB_TOKEN"]
                .into_iter()
                .find_map(|k| env::var(k).ok().filter(|v| !v.is_empty()))
            {
                Some(value) => value,
                None => {
                    let output = operation_budget::output_until(
                        Command::new("gh").args(["auth", "token", "--hostname", "github.com"]),
                        deadline,
                    )?;
                    if !output.status.success() {
                        return Err("GitHub credential unavailable".into());
                    }
                    String::from_utf8(output.stdout)?.trim().to_owned()
                }
            };
            if token.is_empty() || !token.bytes().all(|b| b.is_ascii_graphic()) {
                return Err("invalid GitHub credential".into());
            }
            let codec = if probe_codec
                && cache_enabled(
                    &env::var("LEAN_MODULE_ACTIONS_CACHE").unwrap_or_default(),
                    &env::var("ACTIONS_CACHE_MODE").unwrap_or_default(),
                ) {
                Some(compression(deadline))
            } else {
                None
            };
            Ok(Self::with_http(
                Http::bounded(deadline),
                repo,
                format!("Bearer {token}"),
                deadline,
                codec,
            ))
        }

        fn with_http(
            http: Http,
            repo: String,
            credential: String,
            deadline: Instant,
            codec: Option<Compression>,
        ) -> Self {
            Self {
                http,
                compiler: None,
                trace_tag_retries: false,
                repo,
                credential,
                deadline,
                codec,
                catalogs: HashMap::new(),
                release_ids: HashMap::new(),
                absent: HashSet::new(),
                refused_parts: HashSet::new(),
                reuse: false,
                checked_layout: None,
                legacy: None,
            }
        }

        #[cfg(test)]
        pub(in crate::report_cache) fn test_worker(http: Http) -> Self {
            Self::with_http(
                http,
                REPORT_RELEASE_REPO.to_owned(),
                "Bearer offline-fixture".to_owned(),
                Instant::now() + Duration::from_secs(300),
                None,
            )
        }

        #[cfg(test)]
        pub(in crate::report_cache) fn test_physical(http: Http) -> Self {
            let mut reader = Self::test_worker(http);
            reader.compiler = Some(CompilerTransport::default());
            reader
        }

        // The protected reuse worker retrieves the current volume list as a
        // single HTTP document. Other readers retain their own metadata policy.
        pub(in crate::report_cache) fn reuse_catalogs(&mut self) {
            self.reuse = true;
        }

        #[cfg(test)]
        pub(in crate::report_cache) fn compiler_summary(&self) -> Option<String> {
            self.compiler.as_ref()?.summary()
        }

        pub(in crate::report_cache) fn api(
            &self,
            path: &str,
        ) -> std::result::Result<Value, Failure> {
            use super::super::transport::Endpoint;
            let release = path.starts_with("releases/tags/");
            let endpoint = if super::worker_catalog(
                self.http.worker_reads(),
                release,
                path.starts_with("git/ref/tags/"),
                self.compiler.is_some(),
                self.reuse,
                path.starts_with("git/matching-refs/tags/"),
            ) {
                Endpoint::WorkerCatalog
            } else {
                Endpoint::Api
            };
            self.read_metadata(path, release, endpoint)
        }

        pub(crate) fn report_listing_page(
            &self,
            units: bool,
            backfill: bool,
            page: u64,
        ) -> Result<Value> {
            Ok(self.read_metadata(
                &listing_path(units, page),
                backfill,
                super::super::transport::Endpoint::Listing,
            )?)
        }

        fn read_metadata(
            &self,
            path: &str,
            retry: bool,
            endpoint: super::super::transport::Endpoint,
        ) -> std::result::Result<Value, Failure> {
            let url = format!("https://api.github.com/repos/{}/{path}", self.repo);
            metadata(
                retry,
                || {
                    if let Some(compiler) = &self.compiler {
                        compiler.api_get();
                    }
                    self.http.catalog(&url, &self.credential, endpoint)
                },
                || self.http.remaining(),
                |delay, error| {
                    if endpoint == super::super::transport::Endpoint::Listing {
                        eprintln!("Retrying Report backfill GET {path} in {}s after a transient read failure.", delay.as_secs());
                    } else if self
                        .compiler
                        .as_ref()
                        .is_some_and(CompilerTransport::is_scoped)
                    {
                        eprintln!("{}", tag_retry(path, delay, error));
                    } else if self.trace_tag_retries || self.compiler.is_some() {
                        println!("{}", tag_retry(path, delay, error));
                    }
                    thread::sleep(delay);
                },
            )
        }

        fn catalog(&mut self, tag: &str, compiler: bool) -> Result<Catalog> {
            if let Some(saved) = self.catalogs.get(tag) {
                return Ok(Arc::clone(saved));
            }
            let page = self.api(&format!("releases/tags/{tag}"))?;
            self.store_catalog(page, tag, compiler)
        }

        fn store_catalog(&mut self, page: Value, tag: &str, compiler: bool) -> Result<Catalog> {
            let id = page["id"].as_u64().filter(|n| *n > 0);
            let (assets, regular) = decode_catalog(page, tag, compiler)?;
            if let Some(id) = id.filter(|_| regular) {
                self.release_ids.insert(tag.into(), id);
            }
            // A Report prerelease can be inspected, but is still changing.
            // Its next miss must consult GitHub again, even in this lane.
            if regular {
                self.absent.remove(tag);
                self.catalogs.insert(tag.into(), Arc::clone(&assets));
            }
            Ok(assets)
        }

        fn published(&mut self, tag: &str, source: &str) -> Result<()> {
            let catalog = self.catalog(tag, true)?;
            let index = catalog
                .get("index.json")
                .ok_or("published compiler prerequisite unavailable")?;
            if index["label"] != "verified-compiler-index" {
                if let Some(proof) = catalog
                    .get("published.json")
                    .filter(|v| v["state"] == "uploaded")
                {
                    let evidence =
                        serde_json::to_vec(&json!({"index_digest":index["digest"],"version":tag}))?;
                    if proof["digest"] != format!("sha256:{:x}", Sha256::digest(evidence)) {
                        return Err("module promotion differs from release index".into());
                    }
                } else {
                    let marker = self.api("git/ref/heads/lean-modules-published")?;
                    if marker["ref"] != "refs/heads/lean-modules-published"
                        || marker["object"]["sha"] != source
                    {
                        return Err("published compiler prerequisite unavailable".into());
                    }
                }
            }
            let reference = self.api(&format!("git/ref/tags/{tag}"))?;
            if reference["object"]["type"] != "commit" || reference["object"]["sha"] != source {
                return Err("module tag differs from its claimed source".into());
            }
            Ok(())
        }

        fn cached(&self, key: &str, sha: &str, size: u64, dest: &fs::File) -> Result<bool> {
            let Some(codec) = self.codec else {
                return Ok(false);
            };
            match sdk::module(&self.http, true, codec, key, sha, size, dest) {
                Ok(hit) => Ok(hit),
                Err(error) => {
                    eprintln!("Actions module cache unavailable: {error}");
                    Ok(false)
                }
            }
        }

        fn fetch(&self, version: &str, name: &str, entry: Entry, dest: &fs::File) -> Result<()> {
            let a = Asset {
                repo: &self.repo,
                compiler: self.compiler.as_ref(),
                id: entry.id,
                version,
                name,
                size: entry.size,
                sha: &entry.sha,
            };
            self.http
                .release_asset(&a, dest, self.deadline, &self.credential)?;
            Ok(())
        }

        fn require_owner_repository(&self) -> Result<()> {
            if self.repo != REPORT_RELEASE_REPO {
                return Err("unexpected Report owner repository".into());
            }
            Ok(())
        }
    }

    use super::super::final_group::{Archive, Releases};

    impl Reader {
        fn writable_part<'a>(&self, tag: &'a str) -> Result<Option<&'a str>> {
            let source = version_source(tag, true, true)?;
            if self.refused_parts.contains(tag) {
                return Err("Report part source already rejected".into());
            }
            Ok(tag.contains("-part-").then_some(source))
        }

        fn check_report_tag(&mut self, tag: &str, source: &str, allow_absent: bool) -> Result<()> {
            if version_source(tag, true, true)? != source {
                return Err("unexpected Report tag".into());
            }
            let result = match self.api(&format!("git/ref/tags/{tag}")) {
                Err(error) if allow_absent && error.status == Some(404) => Ok(()),
                Err(error) => Err(error.into()),
                Ok(row)
                    if super::owner_ref(
                        tag.as_bytes(),
                        source.as_bytes(),
                        row["ref"].as_str().unwrap_or_default().as_bytes(),
                        row["object"]["type"]
                            .as_str()
                            .unwrap_or_default()
                            .as_bytes(),
                        row["object"]["sha"].as_str().unwrap_or_default().as_bytes(),
                    ) =>
                {
                    Ok(())
                }
                Ok(_) => Err("early report tag differs from its claimed source".into()),
            };
            // A read can cache the catalog before rejecting its ref. A rejected
            // creation must also stay terminal during lost-response recovery.
            if result.is_err() && tag.contains("-part-") {
                self.refused_parts.insert(tag.to_owned());
            }
            result
        }

        fn writable(&mut self, tag: &str, page: Value) -> Result<(u64, Catalog)> {
            let id = page["id"]
                .as_u64()
                .filter(|id| *id > 0)
                .ok_or("missing Report Release ID")?;
            let (assets, regular) = decode_catalog(page, tag, false)?;
            if !regular {
                return Err("unexpected module Release".into());
            }
            self.catalogs.insert(tag.into(), Arc::clone(&assets));
            self.release_ids.insert(tag.into(), id);
            Ok((id, assets))
        }

        fn load_volume(&mut self, tag: &str, refresh: bool) -> Result<Option<(u64, Catalog)>> {
            if !refresh {
                if let (Some(id), Some(rows)) = (self.release_ids.get(tag), self.catalogs.get(tag))
                {
                    return Ok(Some((*id, Arc::clone(rows))));
                }
                if self.absent.contains(tag) {
                    return Ok(None);
                }
            }
            self.absent.remove(tag);
            self.release_ids.remove(tag);
            self.catalogs.remove(tag);
            match self.api(&format!("releases/tags/{tag}")) {
                Ok(v) => self.writable(tag, v).map(Some),
                Err(e) if e.status == Some(404) => {
                    self.absent.insert(tag.into());
                    Ok(None)
                }
                Err(e) => Err(e.into()),
            }
        }
    }

    impl Releases for Reader {
        fn volume(&mut self, tag: &str, refresh: bool) -> Result<Option<(u64, Catalog)>> {
            let source = self.writable_part(tag)?;
            let volume = self.load_volume(tag, refresh)?;
            if let (Some(source), Some(_)) = (source, &volume) {
                evidence::Checkpoints::check_tag(self, tag, source)?;
            }
            Ok(volume)
        }

        fn create(&mut self, tag: &str, page: Value) -> Result<(u64, Catalog)> {
            let source = self.writable_part(tag)?;
            if let Some(source) = source {
                if page["tag_name"] != tag || page["target_commitish"] != source {
                    return Err("unexpected Report part destination".into());
                }
                // A tag may already exist without a corresponding Release.
                self.check_report_tag(tag, source, true)?;
            }
            let release = self.http.create_report_volume(&self.credential, &page)?;
            if let Some(source) = source {
                evidence::Checkpoints::check_tag(self, tag, source)?;
            }
            self.absent.remove(tag);
            self.writable(tag, release)
        }
        fn upload(&mut self, release: u64, name: &str, archive: &mut Archive) -> Result<Value> {
            archive.file.rewind()?;
            let response = self.http.upload_report(
                &self.credential,
                release,
                name,
                archive.bytes,
                &mut archive.file,
            )?;
            if response["name"] == name && response["state"] == "uploaded" {
                if let Some((tag, _)) = self.release_ids.iter().find(|(_, id)| **id == release) {
                    if let Some(rows) = self.catalogs.get_mut(tag) {
                        Arc::make_mut(rows).insert(name.to_owned(), response.clone());
                    }
                }
            }
            Ok(response)
        }
        fn cache(&self, key: &str, archive: &mut Archive) {
            let flag = env::var("LEAN_MODULE_ACTIONS_CACHE").unwrap_or_default();
            let mode = normalized(&env::var("ACTIONS_CACHE_MODE").unwrap_or_default());
            let read = super::module_reads(flag.as_bytes(), mode.as_bytes());
            let write = super::module_writes(flag.as_bytes(), mode.as_bytes());
            if !read && !write {
                return;
            }
            let codec = self.codec.unwrap_or_else(|| compression(self.deadline));
            if let Err(err) = sdk::save_module(
                &self.http,
                codec,
                key,
                &archive.sha,
                archive.bytes,
                &mut archive.file,
                read,
                write,
            ) {
                eprintln!("Actions cache put unavailable for {key}: {err}");
            }
        }
    }

    impl OwnerStore for Reader {
        fn check_source(&self, tag: &str, source: &str, allow_absent: bool) -> Result<()> {
            self.require_owner_repository()?;
            if version_source(tag, true, false)? != source {
                return Err("unexpected Report owner tag".into());
            }
            let row = match self.api(&format!("git/ref/tags/{tag}")) {
                Ok(row) => row,
                Err(error) if allow_absent && error.status == Some(404) => return Ok(()),
                Err(error) => return Err(error.into()),
            };
            if !super::owner_ref(
                tag.as_bytes(),
                source.as_bytes(),
                row["ref"].as_str().unwrap_or_default().as_bytes(),
                row["object"]["type"]
                    .as_str()
                    .unwrap_or_default()
                    .as_bytes(),
                row["object"]["sha"].as_str().unwrap_or_default().as_bytes(),
            ) {
                return Err("Report owner tag differs from its source".into());
            }
            Ok(())
        }

        fn fetch_owners(
            &self,
            tag: &str,
            row: &Value,
        ) -> Result<crate::report_cache::owner_release::OwnerDocument> {
            self.require_owner_repository()?;
            version_source(tag, true, false)?;
            if row["name"] != OWNER_LAYOUT {
                return Err("unexpected Report owner asset name".into());
            }
            let meta = entry(row, true)?;
            let size = meta.size;
            let mut file = tempfile::tempfile()?;
            // The transfer checks the complete stream against the catalog size and digest.
            self.fetch(tag, OWNER_LAYOUT, meta, &file)?;
            if file.metadata()?.len() != size {
                return Err("incomplete Report owner asset".into());
            }
            file.rewind()?;
            let mut bytes = Vec::with_capacity(size as usize);
            file.read_to_end(&mut bytes)?;
            crate::owner_layout::decode_owners(&bytes)
        }

        fn remove_empty_owner(&self, id: u64) -> Result<()> {
            self.require_owner_repository()?;
            Ok(self.http.remove_empty_owner(&self.credential, id)?)
        }
    }

    impl Checkpoints for Reader {
        fn volumes(&self, version: &str) -> Result<Value> {
            Ok(self.api(&format!("git/matching-refs/tags/{version}-part-"))?)
        }

        fn fresh(&mut self, version: &str) -> Result<Option<Catalog>> {
            // These catalogs are mutable, even for a regular Release.
            self.absent.remove(version);
            self.release_ids.remove(version);
            self.catalogs.remove(version);
            match self.api(&format!("releases/tags/{version}")) {
                Ok(page) => Ok(Some(self.store_catalog(page, version, false)?)),
                Err(e) if e.status == Some(404) => {
                    self.absent.insert(version.into());
                    Ok(None)
                }
                Err(e) => Err(e.into()),
            }
        }

        fn header(&self, tag: &str, name: &str, row: &Value, sha: &str) -> Result<[u8; 75]> {
            let asset = Asset {
                repo: &self.repo,
                compiler: None,
                id: row["id"].as_u64().ok_or("missing Release asset id")?,
                version: tag,
                name,
                size: row["size"].as_u64().ok_or("missing Release asset size")?,
                sha,
            };
            Ok(self
                .http
                .release_header(&asset, self.deadline, &self.credential)?)
        }
    }

    impl Reader {
        // Physical observations use the original Release order as their
        // index space. Refresh even a regular tag on every pass.
        pub(crate) fn compiler_assets(&self, tag: &str) -> Result<Vec<Value>> {
            match self.api(&format!("releases/tags/{tag}")) {
                Ok(page) => {
                    // The source-pinned compiler catalog requires a Release
                    // ID and indexes by asset name before filtering state.
                    // A later duplicate replaces the first row in place.
                    page.get("id").ok_or("missing compiler Release ID")?;
                    let (rows, _) = release_rows(page, tag, false)?;
                    let mut positions = std::collections::BTreeMap::new();
                    let mut assets = Vec::with_capacity(rows.len());
                    for row in rows {
                        let name = row["name"].as_str().ok_or("invalid Release asset")?;
                        super::super::unit_owners::record(
                            &mut positions,
                            &mut assets,
                            name.to_owned(),
                            row,
                        );
                    }
                    Ok(assets)
                }
                Err(e) if e.status == Some(404) => Ok(Vec::new()),
                Err(e) => Err(e.into()),
            }
        }

        // Share the HTTP client across concurrent reads, never the mutable
        // catalog tables. Each worker borrows the same absolute deadline.
        pub(in crate::report_cache) fn origin_reader(
            &self,
        ) -> impl Fn(&str, &Value, &str) -> std::result::Result<Value, Failure> + Sync + '_
        {
            let (http, repo, credential, deadline, compiler) = (
                &self.http,
                self.repo.as_str(),
                self.credential.as_str(),
                self.deadline,
                self.compiler.as_ref(),
            );
            move |version, row, sha| {
                let asset = Asset {
                    repo,
                    compiler,
                    id: row["id"].as_u64().unwrap_or_default(),
                    version,
                    name: row["name"].as_str().unwrap_or_default(),
                    size: row["size"].as_u64().unwrap_or_default(),
                    sha,
                };
                asset.origin(
                    deadline,
                    |request| http.asset_request(request, deadline, credential),
                    thread::sleep,
                )
            }
        }

        pub(crate) fn compiler_split(&self, tag: &str, name: &str, row: &Value) -> Result<Value> {
            let meta = wave_entry(row)?;
            let mut file = tempfile::tempfile()?;
            self.fetch(tag, name, meta, &file)?;
            file.rewind()?;
            let mut bytes = Vec::new();
            file.read_to_end(&mut bytes)?;
            unique_json::decode(&bytes)
        }

        pub(crate) fn compiler_partial<'a>(
            &self,
            tag: &str,
            name: &str,
            row: &'a Value,
            fingerprint: &str,
        ) -> Result<Option<&'a str>> {
            checkpoint_with(row, fingerprint, |sha| {
                let asset = Asset {
                    repo: &self.repo,
                    compiler: self.compiler.as_ref(),
                    id: row["id"].as_u64().ok_or("missing Release asset id")?,
                    version: tag,
                    name,
                    size: row["size"].as_u64().ok_or("missing Release asset size")?,
                    sha,
                };
                Ok(asset.compiler_header(
                    self.deadline,
                    |req| {
                        self.http
                            .asset_request(req, self.deadline, &self.credential)
                    },
                    thread::sleep,
                )?)
            })
        }

        fn verified_read(&self) -> Result<()> {
            if !super::verified_in_budget(self.http.worker_reads(), Instant::now() >= self.deadline)
            {
                return Err(Failure::unavailable("Release operation deadline exhausted").into());
            }
            Ok(())
        }

        fn index_file(&self, tag: &str, compiler: bool, meta: Entry) -> Result<Value> {
            let source = version_source(tag, !compiler, false)?;
            let key = format!("lean-module-index-{}", &tag[PREFIX.len()..]);
            let mut file = tempfile::tempfile()?;
            let size = meta.size;
            let hit = self.cached(&key, &meta.sha, size, &file)?;
            super::resolve(hit, || self.fetch(tag, "index.json", meta, &file))?;
            self.verified_read()?;
            if file.metadata()?.len() != size {
                return Err("incomplete module index".into());
            }
            file.rewind()?;
            let mut data = Vec::with_capacity(size as usize);
            file.read_to_end(&mut data)?;
            let v = unique_json::decode(&data)?;
            let kind = if compiler { "compiler" } else { "report" };
            if v["schema"] != "lean-module-shards-v1"
                || v["version"] != tag
                || v["source"] != source
                || v.get("kind").map_or(!compiler, |k| k != kind)
            {
                return Err("module index identity differs from its version".into());
            }
            Ok(v)
        }
    }
    use super::super::{evidence, evidence_history};
    use crate::publication_policy::{commit_id, verified_index};

    impl Reader {
        pub(crate) fn worker_parent(&self, run: u64) -> Result<Value> {
            Ok(self.http.worker_parent(run, &self.credential)?)
        }

        pub(crate) fn worker_published(&mut self, tag: &str) -> Result<bool> {
            version_source(tag, false, false)?;
            // The worker refreshes the catalog before checking publication.
            // A rolling marker or the index can move between these reads.
            self.fresh(tag)?;
            Ok(evidence::History::published(self, tag)?.is_some())
        }

        pub(crate) fn for_worker(slot: &mut Option<Self>, deadline: Instant) -> Result<&mut Self> {
            let reader = Self::for_wave(slot, deadline)?;
            reader.http.preserve_resets();
            Ok(reader)
        }

        pub(crate) fn for_catalogs<'a>(
            slot: &'a mut Option<Self>,
            deadline: Instant,
            source: &str,
        ) -> Result<&'a mut Self> {
            let reader = Self::resume(slot, deadline, false)?;
            reader.http.preserve_resets();
            // The coordinator can replace its plan after an upload to the current
            // generation. Refresh only this source and its overflow parts.
            let retain = |tag: &str| historical_catalog(source, tag);
            reader.catalogs.retain(|tag, _| retain(tag));
            reader.release_ids.retain(|tag, _| retain(tag));
            reader.absent.retain(|tag| retain(tag));
            Ok(reader)
        }

        pub(crate) fn for_wave(slot: &mut Option<Self>, deadline: Instant) -> Result<&mut Self> {
            Self::resume(slot, deadline, true)
        }

        fn resume(
            slot: &mut Option<Self>,
            deadline: Instant,
            probe_codec: bool,
        ) -> Result<&mut Self> {
            if let Some(reader) = slot {
                reader.deadline = deadline;
                reader.http = Http::bounded(deadline);
                return Ok(reader);
            }
            let reader = Self::connect(deadline, probe_codec)?;
            reader.require_owner_repository()?;
            Ok(slot.insert(reader))
        }

        pub(in crate::report_cache) fn accepted(&self, tag: &str) -> Result<bool> {
            Ok(self.wave_index(tag, false)?.is_some())
        }

        fn wave_index(&self, tag: &str, compiler: bool) -> Result<Option<(Catalog, Entry)>> {
            let source = version_source(tag, !compiler, false)?;
            let page = match self.api(&format!("releases/tags/{tag}")) {
                Ok(page) => page,
                Err(e) if e.status == Some(404) => return Ok(None),
                Err(e) => return Err(e.into()),
            };
            if page["tag_name"] != tag {
                return Err("unexpected module Release".into());
            }
            if page["draft"] == true || page["prerelease"] == true {
                return Ok(None);
            }
            let (assets, _) = decode_catalog(page, tag, true)?;
            let Some(index) = assets
                .get("index.json")
                .filter(|v| v["state"] == "uploaded")
            else {
                return Ok(None);
            };
            let meta = wave_entry(index)?;
            let label = verified_index(
                b"index.json",
                index["label"].as_str().unwrap_or_default().as_bytes(),
                !compiler,
            );
            let proof = assets
                .get("published.json")
                .filter(|row| row["state"] == "uploaded")
                .map(|row| {
                    let claim = json!({"index_digest":index["digest"],"version":tag}).to_string();
                    row["digest"] == format!("sha256:{:x}", Sha256::digest(claim.as_bytes()))
                });
            match evidence::acceptance(compiler, label, proof) {
                Some(false) => return Err("module promotion differs from release index".into()),
                Some(true) => (),
                None => {
                    let marker = if compiler {
                        "heads/lean-modules-published"
                    } else {
                        "heads/lean-modules-published-report"
                    };
                    let row = match self.api(&format!("git/ref/{marker}")) {
                        Ok(row) => row,
                        Err(e) if e.status == Some(404) => return Ok(None),
                        Err(e) => return Err(e.into()),
                    };
                    let value = row["object"]["sha"].as_str().unwrap_or_default();
                    if row["ref"] != format!("refs/{marker}") || !commit_id(value.as_bytes()) {
                        return Err("invalid published module cache ref".into());
                    }
                    if value != source {
                        return Ok(None);
                    }
                }
            }
            Ok(Some((assets, meta)))
        }

        pub(in crate::report_cache) fn wave_catalog(
            &mut self,
            tag: &str,
        ) -> Result<Option<Catalog>> {
            if self.absent.contains(tag) {
                return Ok(None);
            }
            if let Some(rows) = self.catalogs.get(tag) {
                return Ok(Some(rows.clone()));
            }
            self.fresh(tag)
        }
    }

    // Historical Release indexes and layouts accept either digest spelling.
    // Published shard confirmation below still requires the complete prefix.
    fn wave_entry(row: &Value) -> Result<Entry> {
        if let Some(digest) = row["digest"]
            .as_str()
            .filter(|s| policy::report_digest(s.as_bytes()))
        {
            let mut normalized = row.clone();
            normalized["digest"] = json!(format!("sha256:{digest}"));
            entry(&normalized, true)
        } else {
            entry(row, true)
        }
    }

    impl evidence::History for Reader {
        fn latest(&mut self, compiler: bool) -> Result<Option<Value>> {
            let found = evidence_history::latest(
                compiler,
                self.deadline,
                || {
                    let branch = self.api("branches/dev")?;
                    if branch["protected"] != true {
                        return Err("module discovery requires protected dev".into());
                    }
                    Ok(branch["commit"]["sha"]
                        .as_str()
                        .ok_or("missing protected dev tip")?
                        .to_owned())
                },
                |tag| self.wave_index(tag, compiler),
            )?;
            let Some((tag, (assets, meta))) = found else {
                return Ok(None);
            };
            self.absent.remove(&tag);
            self.catalogs.insert(tag.to_owned(), assets);
            self.index_file(&tag, compiler, meta).map(Some)
        }

        fn published(&mut self, tag: &str) -> Result<Option<Value>> {
            self.publication(tag, true)
        }

        fn confirmed(&mut self, compiler: bool, _group: &str, row: &Value) -> Result<bool> {
            let tag = row["version"].as_str().ok_or("missing shard version")?;
            version_source(tag, !compiler, true)?;
            let Some(catalog) = self.wave_catalog(tag)? else {
                return Ok(false);
            };
            let name = row["asset"].as_str().ok_or("missing published asset")?;
            let Some(asset) = catalog.get(name) else {
                return Ok(false);
            };
            let digest = format!(
                "sha256:{}",
                row["sha256"].as_str().ok_or("missing shard digest")?
            );
            Ok(evidence::confirmed(
                asset["state"] == "uploaded",
                asset["size"].as_u64().ok_or("missing Release asset size")?,
                row["bytes"].as_u64().ok_or("missing shard size")?,
                asset["digest"].as_str().unwrap_or_default().as_bytes(),
                digest.as_bytes(),
            ))
        }
    }

    impl Reader {
        pub(in crate::report_cache) fn publication(
            &mut self,
            tag: &str,
            compiler: bool,
        ) -> Result<Option<Value>> {
            let Some((assets, meta)) = self.wave_index(tag, compiler)? else {
                return Ok(None);
            };
            let source = version_source(tag, !compiler, false)?;
            let reference = self.api(&format!("git/ref/tags/{tag}"))?;
            if reference["object"]["type"] != "commit" || reference["object"]["sha"] != source {
                return Err("module tag differs from its claimed source".into());
            }
            self.absent.remove(tag);
            self.catalogs.insert(tag.to_owned(), assets);
            self.index_file(tag, compiler, meta).map(Some)
        }

        pub(in crate::report_cache) fn require_tag(
            &self,
            version: &str,
            source: &str,
        ) -> Result<()> {
            if version_source(
                version,
                version.ends_with("-report") || version.contains("-report-part-"),
                true,
            )? != source
            {
                return Err("unexpected source tag".into());
            }
            let row = self.api(&format!("git/ref/tags/{version}"))?;
            if !super::owner_ref(
                version.as_bytes(),
                source.as_bytes(),
                row["ref"].as_str().unwrap_or_default().as_bytes(),
                row["object"]["type"]
                    .as_str()
                    .unwrap_or_default()
                    .as_bytes(),
                row["object"]["sha"].as_str().unwrap_or_default().as_bytes(),
            ) {
                return Err("early report tag differs from its source".into());
            }
            Ok(())
        }

        pub(in crate::report_cache) fn document(
            &mut self,
            version: &str,
            name: &str,
        ) -> Result<Option<Value>> {
            let report = match name {
                "report-progress-v1.json" | "report-compiler-owners-v1.json" => true,
                "compiler-plan-v2.json" | "compiler-plan-v1.json" => false,
                _ => return Err("unknown module publication document".into()),
            };
            version_source(version, report, false)?;
            let assets = self.wave_catalog(version)?;
            let asset = assets.as_ref().and_then(|rows| rows.get(name));
            let Some(asset) = asset.filter(|r| !(r["state"] == "starter" && r["size"] == 0)) else {
                return Ok(None);
            };
            let meta = wave_entry(asset)?;
            let mut file = tempfile::tempfile()?;
            self.fetch(version, name, meta, &file)?;
            file.rewind()?;
            let mut data = Vec::new();
            file.read_to_end(&mut data)?;
            Ok(Some(unique_json::decode(&data)?))
        }

        fn read_layout(
            &mut self,
            version: &str,
            catalog: Option<Catalog>,
        ) -> Result<Option<Value>> {
            const LAYOUT: &str = "report-progress-v1.json";
            let row = catalog.as_ref().and_then(|assets| assets.get(LAYOUT));
            let Some(row) = row.filter(|r| !(r["state"] == "starter" && r["size"] == 0)) else {
                self.legacy = None;
                return Ok(None);
            };
            let meta = wave_entry(row)?;
            let address = (meta.id, meta.size, meta.sha.clone());
            if let Some((held, layout)) = &self.legacy {
                if *held == address {
                    return Ok(Some(layout.clone()));
                }
            }
            let mut file = tempfile::tempfile()?;
            self.fetch(version, LAYOUT, meta, &file)?;
            file.rewind()?;
            let mut data = Vec::new();
            file.read_to_end(&mut data)?;
            let layout = evidence::layout(&data)?;
            self.legacy = Some((address, layout.clone()));
            Ok(Some(layout))
        }
    }

    impl evidence::Checkpoints for Reader {
        fn layout(&mut self, version: &str) -> Result<Option<Value>> {
            version_source(version, true, false)?;
            let now = crate::poll::monotonic_ns()?;
            let refresh = super::super::owner_release::needs_refresh(self.checked_layout, now);
            let catalog = if refresh {
                let catalog = self.fresh(version)?;
                self.checked_layout = Some(now);
                catalog
            } else {
                self.wave_catalog(version)?
            };
            self.read_layout(version, catalog)
        }

        fn assigned_layout(&mut self, version: &str) -> Result<Option<Value>> {
            // The worker already observed this catalog when binding its owner
            // or checking the current physical shards. Only waves poll again.
            version_source(version, true, false)?;
            let catalog = self.wave_catalog(version)?;
            self.read_layout(version, catalog)
        }
        fn check_tag(&mut self, tag: &str, source: &str) -> Result<()> {
            self.check_report_tag(tag, source, false)
        }
        fn parts(&mut self, version: &str) -> Result<Vec<String>> {
            candidates(version, self.volumes(version)?)
        }
        fn assets(&mut self, tag: &str) -> Result<Option<Catalog>> {
            self.fresh(tag)
        }
        fn matches(
            &self,
            tag: &str,
            name: &str,
            row: &Value,
            sha: &str,
            fingerprint: &str,
        ) -> Result<bool> {
            if row["size"].as_u64().unwrap_or_default() < 75 {
                return Ok(false);
            }
            Ok(policy::report_header(
                &self.header(tag, name, row, sha)?,
                fingerprint.as_bytes(),
            ))
        }
    }

    impl Publications for Reader {
        fn index(&mut self, tag: &str, compiler: bool) -> Result<Value> {
            let source = version_source(tag, !compiler, false)?;
            let catalog = self.catalog(tag, compiler)?;
            let row = catalog
                .get("index.json")
                .ok_or("missing complete module version index")?;
            let meta = entry(row, true)?;
            if compiler {
                self.published(tag, source)?;
            }
            self.index_file(tag, compiler, meta)
        }

        fn shard(
            &mut self,
            combined: bool,
            version: &str,
            asset: &str,
            key: &str,
            sha: &str,
            size: u64,
            dest: &fs::File,
        ) -> Result<()> {
            self.read_shard(combined, version, asset, key, sha, size, dest)
                .map(drop)
        }
    }

    impl Reader {
        // A scoped restore records the transport that supplied each shard.
        pub(in crate::report_cache) fn read_shard(
            &mut self,
            combined: bool,
            version: &str,
            asset: &str,
            key: &str,
            sha: &str,
            size: u64,
            dest: &fs::File,
        ) -> Result<bool> {
            version_source(version, !combined, true)?;
            if !segment(asset)
                || !super::complete(false, true, policy::report_digest(sha.as_bytes()), size)
            {
                return Err("invalid versioned shard metadata".into());
            }
            if self.deadline <= Instant::now() {
                return Err(Failure::unavailable("Release operation deadline exhausted").into());
            }
            let cached = self.cached(key, sha, size, dest)?;
            super::resolve(cached, || {
                // Only the compiler index requires publication. A pinned
                // physical part may be a non-draft prerelease in either format.
                // A mutable prerelease may disappear between confirmation
                // and a cache miss. A missing address contradicts the index.
                let catalog = self
                    .wave_catalog(version)?
                    .ok_or("missing versioned Release")?;
                let row = catalog.get(asset).ok_or("missing versioned shard")?;
                let meta = entry(row, false)?;
                if meta.size != size || meta.sha != sha {
                    return Err("versioned shard metadata differs from index".into());
                }
                self.fetch(version, asset, meta, dest)
            })?;
            self.verified_read()?;
            Ok(cached)
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::report_cache::{evidence_current, final_group::Destination};

        fn with_volume_reader(
            replies: Vec<(String, u16, Value)>,
            check: impl FnOnce(&mut Reader) -> Result<()>,
        ) -> Result<()> {
            use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
            use ureq::{
                http::{Request, Response},
                middleware::MiddlewareNext,
                Agent, Body, SendBody,
            };

            let expected = replies.len();
            let count = Arc::new(AtomicUsize::new(0));
            let calls = Arc::clone(&count);
            let agent = Agent::config_builder()
                .http_status_as_error(false)
                .middleware(move |request: Request<SendBody>, _: MiddlewareNext<'_>| {
                    let (path, code, body) = &replies[calls.fetch_add(1, Relaxed)];
                    assert_eq!(
                        request.method(),
                        if path == "releases" { "POST" } else { "GET" }
                    );
                    assert_eq!(
                        request.uri().to_string(),
                        format!("https://api.github.com/repos/{REPORT_RELEASE_REPO}/{path}")
                    );
                    Ok(Response::builder()
                        .status(*code)
                        .body(Body::builder().data(body.to_string().into_bytes()))
                        .unwrap())
                })
                .build()
                .new_agent();
            check(&mut Reader::test_physical(Http::test_reader(agent)))?;
            assert_eq!(count.load(Relaxed), expected);
            Ok(())
        }

        fn reference(tag: &str, sha: &str) -> (String, u16, Value) {
            (
                format!("git/ref/tags/{tag}"),
                200,
                json!({"ref":format!("refs/tags/{tag}"),"object":{"type":"commit","sha":sha}}),
            )
        }

        fn release(tag: &str, id: u64, rows: Value) -> Value {
            json!({"tag_name":tag,"id":id,"draft":false,"prerelease":false,"assets":rows})
        }

        #[test]
        fn rejected_evidence_cannot_confirm_the_same_digest_or_upload_to_that_part() -> Result<()> {
            let source = "a".repeat(40);
            let version = format!("lean-modules-{source}-report");
            let part = format!("{version}-part-2");
            let name = "D5.tar.gz-report";
            let sha = "b".repeat(64);
            let rows: Vec<_> = (0..900)
                .map(|n| json!({"name":format!("full-{n}")}))
                .collect();
            let asset =
                json!({"name":name,"state":"uploaded","size":75,"digest":format!("sha256:{sha}")});
            with_volume_reader(
                vec![
                    reference(&version, &source),
                    (
                        format!("git/matching-refs/tags/{version}-part-"),
                        200,
                        json!([{"ref":format!("refs/tags/{part}")}]),
                    ),
                    (
                        format!("releases/tags/{version}"),
                        200,
                        release(&version, 1, json!(rows)),
                    ),
                    (
                        format!("releases/tags/{part}"),
                        200,
                        release(&part, 2, json!([asset])),
                    ),
                    reference(&part, &"c".repeat(40)),
                ],
                |reader| {
                    let (found, _) = evidence_current::catalog_rows(
                        reader,
                        &version,
                        &source,
                        [(name, "D5")].into(),
                    )?;
                    assert!(found.is_empty());
                    assert!(reader.catalogs[&part].contains_key(name));
                    let dest = Destination {
                        source,
                        version,
                        lane: 0,
                        width: 1,
                    };
                    let mut archive = Archive {
                        file: tempfile::tempfile()?,
                        bytes: 75,
                        sha,
                    };
                    for key in [name, "other.tar.gz-report"] {
                        let planned = json!({"key":key,"asset":key,"artifact_kind":"report"});
                        let error = dest.save(reader, &planned, &mut archive).unwrap_err();
                        assert!(error.to_string().contains("source already rejected"));
                    }
                    Ok(())
                },
            )
        }

        #[test]
        fn writable_parts_check_the_ref_on_load_cache_hits_and_refresh() -> Result<()> {
            let source = "a".repeat(40);
            let tag = format!("lean-modules-{source}-report-part-2");
            let page = || {
                (
                    format!("releases/tags/{tag}"),
                    200,
                    release(&tag, 2, json!([])),
                )
            };
            for refresh in [false, true] {
                let mut replies = vec![page(), reference(&tag, &source), reference(&tag, &source)];
                if refresh {
                    replies.push(page());
                }
                replies.push(reference(&tag, &"c".repeat(40)));
                with_volume_reader(replies, |reader| {
                    for _ in 0..2 {
                        assert_eq!(reader.volume(&tag, false)?.unwrap().0, 2);
                    }
                    assert!(reader.volume(&tag, refresh).is_err());
                    assert!(reader.volume(&tag, true).is_err());
                    Ok(())
                })?;
            }
            Ok(())
        }

        #[test]
        fn creating_a_part_checks_existing_tags_and_the_final_commit() -> Result<()> {
            let source = "a".repeat(40);
            let tag = format!("lean-modules-{source}-report-part-2");
            let request = json!({"tag_name":tag,"target_commitish":source});
            let wrong = "c".repeat(40);
            with_volume_reader(vec![reference(&tag, &wrong)], |reader| {
                assert!(reader.create(&tag, request.clone()).is_err());
                assert!(reader.volume(&tag, true).is_err());
                Ok(())
            })?;
            for target in [&source, &wrong] {
                with_volume_reader(
                    vec![
                        (format!("git/ref/tags/{tag}"), 404, json!({})),
                        ("releases".into(), 201, release(&tag, 2, json!([]))),
                        reference(&tag, target),
                    ],
                    |reader| {
                        let result = reader.create(&tag, request.clone());
                        if target == &source {
                            assert_eq!(result?.0, 2);
                        } else {
                            assert!(result.is_err());
                            assert!(reader.volume(&tag, true).is_err());
                        }
                        Ok(())
                    },
                )?;
            }
            Ok(())
        }

        #[test]
        fn new_compiler_attempt_refreshes_the_current_tag_and_its_parts_only() {
            let current = "a".repeat(40);
            let previous = "b".repeat(40);
            for suffix in ["", "-part-2", "-part-183"] {
                let tag = format!("lean-modules-{current}{suffix}");
                assert!(!historical_catalog(&current, &tag));
                assert!(!historical_catalog("", &tag));
                assert!(historical_catalog(&previous, &tag));
            }
            assert!(!historical_catalog(&previous, "invalid"));
        }

        #[test]
        fn a_truncated_catalog_cannot_be_replaced_by_a_later_success() {
            use std::io::{self, ErrorKind};
            use ureq::{http::Response, Body};
            struct Truncated;
            impl Read for Truncated {
                fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
                    Err(ErrorKind::UnexpectedEof.into())
                }
            }
            let mut calls = 0;
            let failure = metadata(
                true,
                || {
                    calls += 1;
                    if calls > 1 {
                        return Ok(json!({"id": 71}));
                    }
                    let reply = Response::new(Body::builder().reader(Truncated));
                    super::super::super::transport::inherited_catalog(reply)
                },
                || Duration::from_secs(60),
                |_, _| {},
            )
            .unwrap_err();
            assert_eq!(calls, 1);
            assert!(failure.catalog_framing);
        }

        #[test]
        fn worker_index_and_shard_verification_must_finish_before_their_deadline() {
            assert!(!super::super::verified_in_budget(true, true));
            assert!(super::super::verified_in_budget(true, false));
            assert!(super::super::verified_in_budget(false, true));
        }

        #[test]
        fn owner_tag_must_resolve_to_the_exact_commit() {
            let matches = |reference: &str, kind: &str, sha: &str| {
                super::super::owner_ref(
                    b"reports",
                    b"abc",
                    reference.as_bytes(),
                    kind.as_bytes(),
                    sha.as_bytes(),
                )
            };
            assert!(matches("refs/tags/reports", "commit", "abc"));
            assert!(!matches("refs/tags/reports-1", "commit", "abc"));
            assert!(!matches("refs/heads/reports", "commit", "abc"));
            assert!(!matches("refs/tags/reports", "tag", "abc"));
            assert!(!matches("refs/tags/reports", "commit", "def"));
        }

        #[test]
        fn module_reads_follow_the_runner_mode_and_the_literal_opt_in() {
            for mode in ["none", "read", " READ "] {
                assert!(!super::super::module_writes(
                    b"1",
                    normalized(mode).as_bytes()
                ));
            }
            for mode in ["write-only", "read-only", "write", "unknown", ""] {
                assert!(super::super::module_writes(b"1", mode.as_bytes()));
                assert!(!super::super::module_writes(b"true", mode.as_bytes()));
            }
            for mode in ["none", "write-only", " NONE\t", "\u{feff}Write-Only\u{a0}"] {
                assert!(!cache_enabled("1", mode), "{mode:?}");
            }
            for mode in ["", "read", "write", "unknown", "\u{85}none", "write-only-X"] {
                assert!(cache_enabled("1", mode), "{mode:?}");
                for flag in ["", "0", "true", " 1", "1\n"] {
                    assert!(!cache_enabled(flag, mode), "{flag:?} {mode:?}");
                }
            }
        }

        #[test]
        fn listing_uses_the_dev_ref_and_newest_first_for_both_families() {
            for (units, family, page) in [(false, "facet", 1), (true, "unit", 23)] {
                assert_eq!(
                    listing_path(units, page),
                    format!("actions/caches?ref=refs%2Fheads%2Fdev&key=lean-report-{family}-v1-&sort=created_at&direction=desc&per_page=100&page={page}")
                );
            }
        }

        #[test]
        fn only_backfill_retries_listing_disconnects_and_transient_statuses() {
            for backfill in [false, true] {
                let mut errors = [
                    Failure::interrupted(),
                    Failure::http(500),
                    Failure::http(502),
                    Failure::http(504),
                ]
                .into_iter();
                let mut waits = Vec::new();
                let error = metadata(
                    backfill,
                    || Err(errors.next().expect("retry limit exceeded")),
                    || Duration::from_secs(8),
                    |delay, _| waits.push(delay.as_secs()),
                )
                .unwrap_err();
                if backfill {
                    assert_eq!(waits, [1, 2, 4]);
                    assert_eq!(error.status, Some(504));
                } else {
                    assert!(waits.is_empty());
                    assert!(error.interrupted);
                }
            }
        }

        #[test]
        fn physical_metadata_retries_log_the_transient_status_or_disconnect() {
            let path = "releases/tags/lean-modules-pinned";
            let mut replies = [
                Err(Failure::http(503)),
                Err(Failure::interrupted()),
                Err(Failure::http(502)),
                Ok(json!([])),
            ]
            .into_iter();
            let mut lines = Vec::new();
            metadata(
                true,
                || replies.next().expect("unexpected metadata retry"),
                || Duration::from_secs(10),
                |delay, error| lines.push(tag_retry(path, delay, error)),
            )
            .unwrap();
            assert_eq!(lines, [
                "Retrying GET releases/tags/lean-modules-pinned in 1s after HTTP 503.",
                "Retrying GET releases/tags/lean-modules-pinned in 2s after RemoteDisconnected.",
                "Retrying GET releases/tags/lean-modules-pinned in 4s after HTTP 502.",
            ]);
        }

        #[test]
        fn fresh_volume_retries_only_transient_metadata_within_the_same_deadline() {
            let mut calls = 0;
            let mut waits = vec![];
            let reply = metadata(
                true,
                || {
                    calls += 1;
                    if calls == 1 {
                        Err(Failure::http(503))
                    } else {
                        Ok(json!("complete"))
                    }
                },
                || Duration::from_secs(2),
                |delay, _| waits.push(delay.as_secs()),
            )
            .unwrap();
            assert_eq!(reply, "complete");
            assert_eq!(waits, [1]);
            assert_eq!(calls, 2);
            for (retry, status, budget) in [
                (true, 404, 10),
                (true, 403, 10),
                (true, 429, 10),
                (true, 501, 10),
                (true, 503, 1),
                (false, 503, 10),
            ] {
                let error = metadata(
                    retry,
                    || Err(Failure::http(status)),
                    || Duration::from_secs(budget),
                    |_, _| panic!("unexpected retry"),
                )
                .unwrap_err();
                assert_eq!(error.status, Some(status));
            }
        }

        struct Mock {
            calls: std::cell::RefCell<Vec<String>>,
            main: Option<Value>,
            part: Option<Value>,
        }

        impl Checkpoints for Mock {
            fn volumes(&self, version: &str) -> Result<Value> {
                self.calls.borrow_mut().push("refs".into());
                Ok(json!([
                    "2", "02", "2", "1", "10000000", "9999999", "2-extra", "+3"
                ]
                .map(
                    |part| json!({"ref":format!("refs/tags/{version}-part-{part}")})
                )))
            }

            fn fresh(&mut self, version: &str) -> Result<Option<Catalog>> {
                let part = version.split_once("-part-").map_or("main", |p| p.1);
                self.calls.borrow_mut().push(part.into());
                let page = match part {
                    "main" => &self.main,
                    "2" => &self.part,
                    "9999999" => return Ok(None),
                    _ => panic!("unexpected catalog {part}"),
                };
                Ok(page
                    .as_ref()
                    .map(|row| Arc::new(HashMap::from([("B-report".to_owned(), row.clone())]))))
            }

            fn header(&self, _: &str, name: &str, row: &Value, _: &str) -> Result<[u8; 75]> {
                assert_eq!(name, "B-report");
                self.calls.borrow_mut().push("header".into());
                let mut header = [0; 75];
                header[..4].copy_from_slice(&[31, 139, 8, 8]);
                match row["probe"].as_str() {
                    Some("error") => return Err("interrupted header".into()),
                    Some("wrong") => (),
                    _ => header[10..74].fill(b'c'),
                }
                Ok(header)
            }
        }

        #[test]
        fn failure_within_a_volume_keeps_the_accepted_prefix_and_stops_probing() {
            use super::super::{scan, ProbeError};
            for conflict in [true, false] {
                let mut found = vec![None, Some(vec![2]), None];
                let calls = std::cell::RefCell::new(Vec::new());
                let result = scan(&mut found, |i| {
                    calls.borrow_mut().push(i);
                    match i {
                        0 => Ok(Some(vec![1])),
                        1 if conflict => Ok(Some(vec![3])),
                        1 => Err("timed out"),
                        _ => panic!("read after the first failure"),
                    }
                });
                match result {
                    Err((1, ProbeError::Conflict)) if conflict => (),
                    Err((1, ProbeError::Read("timed out"))) if !conflict => (),
                    _ => panic!("expected the original failure at index one"),
                }
                assert_eq!(found, [Some(vec![1]), Some(vec![2]), None]);
                assert_eq!(calls.take(), [0, 1]);
            }
        }

        #[test]
        fn completion_scans_sibling_volumes_until_the_first_conflict() {
            let version = format!("lean-modules-{}-report", "a".repeat(40));
            let fp = "c".repeat(64);
            let wanted = [
                ("A", "A-report", fp.as_str()),
                ("B", "B-report", fp.as_str()),
            ];
            let row =
                json!({"state":"uploaded","size":75,"digest":format!("sha256:{}", "d".repeat(64))});
            let mut remote = Mock {
                calls: Default::default(),
                main: Some(row.clone()),
                part: Some(row.clone()),
            };
            assert!(outstanding(&mut remote, &version, &[]).unwrap().is_empty());
            assert!(remote.calls.borrow().is_empty());
            let pending = outstanding(&mut remote, &version, &wanted).unwrap();
            assert_eq!(pending, BTreeSet::from(["A"]));
            assert_eq!(
                remote.calls.take(),
                ["refs", "main", "header", "2", "header", "9999999"]
            );
            remote.part.as_mut().unwrap()["digest"] = json!("e".repeat(64));
            assert_eq!(
                outstanding(&mut remote, &version, &wanted)
                    .unwrap_err()
                    .to_string(),
                "conflicting partials for module shard: B"
            );
            assert_eq!(
                remote.calls.take(),
                ["refs", "main", "header", "2", "header"]
            );
            remote.main.as_mut().unwrap()["probe"] = json!("error");
            assert_eq!(
                outstanding(&mut remote, &version, &wanted)
                    .unwrap_err()
                    .to_string(),
                "interrupted header"
            );
            assert_eq!(remote.calls.take(), ["refs", "main", "header"]);
        }

        #[test]
        fn valid_labels_skip_probes_and_invalid_labels_never_fall_back_to_headers() {
            let remote = Mock {
                calls: Default::default(),
                main: None,
                part: None,
            };
            let fp = "c".repeat(64);
            for (field, value, found, reads) in [
                ("label", json!(fp), true, 0),
                ("label", json!("d".repeat(64)), false, 0),
                ("label", json!(""), true, 1),
                ("probe", json!("wrong"), false, 1),
                ("size", json!(74), false, 0),
                ("state", json!("starter"), false, 0),
                ("digest", json!("invalid"), false, 0),
            ] {
                let mut row = json!({"state":"uploaded","size":75,"digest":"f".repeat(64)});
                row[field] = value;
                assert_eq!(
                    checkpoint(&remote, "main", "B-report", &row, &fp)
                        .unwrap()
                        .is_some(),
                    found
                );
                assert_eq!(remote.calls.take().len(), reads);
            }
        }

        #[test]
        fn prereleases_are_uncached_and_cannot_authorize_a_compiler_index() {
            let mut release = json!({"tag_name":"t","draft":false,"prerelease":true,"assets":[{"name":"index.json"}]});
            assert!(decode_catalog(release.clone(), "t", true).is_err());
            assert!(!decode_catalog(release.clone(), "t", false).unwrap().1);
            release["prerelease"] = json!(false);
            for compiler in [false, true] {
                assert!(decode_catalog(release.clone(), "t", compiler).unwrap().1);
                assert!(decode_catalog(release.clone(), "other", compiler).is_err());
            }
            release["draft"] = json!(true);
            assert!(decode_catalog(release, "t", false).is_err());
        }

        #[test]
        fn only_indexes_are_limited_to_128_mib_and_only_shards_may_use_parts() {
            const LIMIT: u64 = 128 * 1024 * 1024;
            let mut row = json!({"state":"uploaded","id":32,"digest":format!("sha256:{}","e".repeat(64)),"size":LIMIT});
            assert!(entry(&row, true).is_ok());
            row["size"] = json!(LIMIT + 1);
            assert!(entry(&row, true).is_err());
            assert!(entry(&row, false).is_ok());
            row["state"] = json!("pending");
            assert!(entry(&row, false).is_err());
            let source = "1".repeat(40);
            let tag = format!("lean-modules-{source}-report");
            assert_eq!(version_source(&tag, true, false).unwrap(), source);
            assert!(version_source(&tag, false, false).is_err());
            let old = format!("lean-modules-{source}-part-2");
            assert_eq!(version_source(&old, false, true).unwrap(), source);
            assert!(version_source(&old, true, true).is_err());
            let part = format!("{tag}-part-10");
            assert_eq!(version_source(&part, true, true).unwrap(), source);
            assert!(version_source(&part, true, false).is_err());
            for suffix in ["", "0", "1", "02", "2/", "21?", "2-part-3"] {
                assert!(version_source(&format!("{tag}-part-{suffix}"), true, true).is_err());
            }
            super::super::resolve::<()>(true, || {
                panic!("cache hits never read the physical catalog")
            })
            .unwrap();
            assert_eq!(
                super::super::resolve(false, || Err("release")),
                Err("release")
            );
        }
    }
}
