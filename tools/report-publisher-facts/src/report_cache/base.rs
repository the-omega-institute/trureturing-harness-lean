//! Read the current compiler, base Report and its paired compiler exactly
//! once per lane. Only the index has a 128 MiB limit. A shard can point to a
//! much older physical Release, which is consulted only on a cache miss.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (uploaded && valid && size > 0 && (!index || size <= 134217728)),
))]
fn complete(index: bool, uploaded: bool, valid: bool, size: u64) -> bool {
    uploaded && valid && size > 0 && (!index || size <= 128 * 1024 * 1024)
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

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{Publications, Reader};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::super::{
        sdk::{self, Compression},
        transport::{Asset, Http, Remote},
    };
    use crate::{
        asset_policy::segment, operation_budget, policy, publication_policy::addressed_tag,
        unique_json,
    };
    use serde_json::{json, Value};
    use sha2::{Digest, Sha256};
    use std::{
        collections::HashMap,
        env, fs,
        io::{Read, Seek},
        process::Command,
        rc::Rc,
        thread,
        time::{Duration, Instant},
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const PREFIX: &str = "lean-modules-";

    pub(crate) trait Publications {
        fn index(&mut self, tag: &str, compiler: bool) -> Result<Value>;
        fn shard(
            &mut self,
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

    fn version_source(tag: &str, report: bool, parts: bool) -> Result<&str> {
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

    type Catalog = Rc<HashMap<String, Value>>;

    pub(crate) struct Reader {
        http: Http,
        repo: String,
        credential: String,
        deadline: Instant,
        codec: Option<Compression>,
        catalogs: HashMap<String, Catalog>,
    }

    fn decode_catalog(mut page: Value, tag: &str, compiler: bool) -> Result<(Catalog, bool)> {
        let regular = page["prerelease"] == false;
        if page["tag_name"] != tag || page["draft"] != false || (compiler && !regular) {
            return Err("unexpected module Release".into());
        }
        let mut assets = HashMap::new();
        for row in page["assets"]
            .as_array_mut()
            .ok_or("missing Release assets")?
        {
            let name = row["name"].as_str().ok_or("invalid Release asset")?;
            if assets.insert(name.to_owned(), row.take()).is_some() {
                return Err("duplicate Release asset".into());
            }
        }
        Ok((Rc::new(assets), regular))
    }

    impl Reader {
        pub(crate) fn new() -> Result<Self> {
            let raw = env::var_os("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS");
            let seconds =
                operation_budget::operation_timeout(raw.as_ref().map(|s| s.as_encoded_bytes()))
                    .ok_or("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS must be 1..21600")?;
            let deadline = Instant::now() + Duration::from_secs(seconds.into());
            let repo = match env::var("STRATALINT_CACHE_REPO") {
                Ok(repo) => repo,
                Err(env::VarError::NotPresent) => "the-omega-institute/trureturing".to_owned(),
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
            let codec = if env::var("LEAN_MODULE_ACTIONS_CACHE").as_deref() == Ok("1") {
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
                Some(if has_zstd {
                    Compression::Zstd
                } else {
                    Compression::Gzip
                })
            } else {
                None
            };
            Ok(Self {
                http: Http::bounded(deadline),
                repo,
                credential: format!("Bearer {token}"),
                deadline,
                codec,
                catalogs: HashMap::new(),
            })
        }

        fn api(&self, path: &str, retry: bool) -> Result<Value> {
            let url = format!("https://api.github.com/repos/{}/{path}", self.repo);
            let mut attempt = 0;
            loop {
                let e = match self.http.catalog(&url, &self.credential) {
                    Ok(v) => return Ok(v),
                    Err(e) => e,
                };
                if !retry {
                    return Err(e.into());
                }
                let Some(delay) = e.retry_catalog(attempt) else {
                    return Err(e.into());
                };
                if delay >= self.http.remaining() {
                    return Err(e.into());
                }
                thread::sleep(delay);
                attempt += 1;
            }
        }

        fn catalog(&mut self, tag: &str, compiler: bool) -> Result<Catalog> {
            if let Some(saved) = self.catalogs.get(tag) {
                return Ok(Rc::clone(saved));
            }
            let page = self.api(&format!("releases/tags/{tag}"), true)?;
            let (assets, regular) = decode_catalog(page, tag, compiler)?;
            // A Report prerelease can be inspected, but is still changing.
            // Its next miss must consult GitHub again, even in this lane.
            if regular {
                self.catalogs.insert(tag.into(), Rc::clone(&assets));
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
                    let marker = self.api("git/ref/heads/lean-modules-published", false)?;
                    if marker["ref"] != "refs/heads/lean-modules-published"
                        || marker["object"]["sha"] != source
                    {
                        return Err("published compiler prerequisite unavailable".into());
                    }
                }
            }
            let reference = self.api(&format!("git/ref/tags/{tag}"), false)?;
            if reference["object"]["type"] != "commit" || reference["object"]["sha"] != source {
                return Err("module tag differs from its claimed source".into());
            }
            Ok(())
        }

        fn cached(&self, key: &str, sha: &str, size: u64, mut dest: &fs::File) -> Result<bool> {
            let Some(codec) = self.codec else {
                return Ok(false);
            };
            let offset = dest.stream_position()?;
            let length = dest.metadata()?.len();
            match sdk::module(&self.http, true, codec, key, sha, size, dest) {
                Ok(hit) => Ok(hit),
                Err(error) => {
                    // Do not start a fallback at a partially advanced cursor.
                    if dest.metadata()?.len() != length || dest.stream_position()? != offset {
                        return Err(error.into());
                    }
                    eprintln!("Actions module cache unavailable: {error}");
                    Ok(false)
                }
            }
        }

        fn fetch(&self, version: &str, name: &str, entry: Entry, dest: &fs::File) -> Result<()> {
            let a = Asset {
                repo: &self.repo,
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
            let key = format!("lean-module-index-{}", &tag[PREFIX.len()..]);
            let mut file = tempfile::tempfile()?;
            let size = meta.size;
            super::resolve(self.cached(&key, &meta.sha, size, &file)?, || {
                self.fetch(tag, "index.json", meta, &file)
            })?;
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

        fn shard(
            &mut self,
            version: &str,
            asset: &str,
            key: &str,
            sha: &str,
            size: u64,
            dest: &fs::File,
        ) -> Result<()> {
            version_source(version, true, true)?;
            if !segment(asset)
                || !super::complete(false, true, policy::report_digest(sha.as_bytes()), size)
            {
                return Err("invalid versioned shard metadata".into());
            }
            super::resolve(self.cached(key, sha, size, dest)?, || {
                let catalog = self.catalog(version, false)?;
                let row = catalog.get(asset).ok_or("missing versioned shard")?;
                let meta = entry(row, false)?;
                if meta.size != size || meta.sha != sha {
                    return Err("versioned shard metadata differs from index".into());
                }
                self.fetch(version, asset, meta, dest)
            })
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        #[test]
        fn prereleases_can_only_be_read_as_uncached_reports() {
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
