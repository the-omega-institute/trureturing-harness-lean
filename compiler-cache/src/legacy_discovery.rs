//! Read-only legacy generation checkpoint discovery for the compiler planner.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(next => ensures
    next == (reserved || (!found && count >= 980))
))]
fn descend(reserved: bool, found: bool, count: usize) -> bool {
    reserved || (!found && count >= 980)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (size>0 && size<=134217728)
))]
fn index_length(size: u64) -> bool {
    size > 0 && size <= 134217728
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (uploaded && digest && id>0 && size==expected)
))]
fn immutable(uploaded: bool, digest: bool, id: u64, size: u64, expected: u64) -> bool {
    uploaded && digest && id > 0 && size == expected
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::module_promotion::runtime::{api, gh, optional};
    use crate::publication_policy::lowercase_hex;
    use serde_json::{Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        error::Error,
        ffi::OsStr,
        fs,
        process::ExitCode,
    };
    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    type Bucket = BTreeMap<String, Value>;
    type Volumes = BTreeMap<String, u64>;
    #[derive(Default)]
    struct Remote {
        buckets: BTreeMap<String, Option<Bucket>>,
        runs: BTreeMap<String, Value>,
    }
    fn fetch_bucket(tag: &str) -> Result<Option<Bucket>> {
        let Some(mut release) = optional(&format!("releases/tags/{tag}"))? else {
            return Ok(None);
        };
        if release["tag_name"] != tag
            || release["draft"] != false
            || release["id"].as_u64().unwrap_or_default() == 0
        {
            return Err("invalid immutable object bucket".into());
        }
        let mut out = Bucket::new();
        for asset in release["assets"]
            .as_array_mut()
            .ok_or("missing bucket assets")?
        {
            let name = asset["name"]
                .as_str()
                .ok_or("invalid bucket asset name")?
                .to_owned();
            if out.insert(name, asset.take()).is_some() {
                return Err("duplicate bucket asset".into());
            }
        }
        Ok(Some(out))
    }
    impl Remote {
        fn locate(&mut self, digest: &str, index: bool) -> Result<Option<&Value>> {
            if !lowercase_hex(digest.as_bytes(), 64) {
                return Err("invalid generation address".into());
            }
            let name = if index {
                format!("checkpoint-{digest}")
            } else {
                digest.to_owned()
            };
            let mut tag = "lean-cache-objects-v1".to_owned();
            for depth in 0..=64 {
                if depth > 0 {
                    tag = format!("lean-cache-objects-v1-{}", &digest[..depth])
                }
                if !self.buckets.contains_key(&tag) {
                    self.buckets.insert(tag.clone(), fetch_bucket(&tag)?);
                }
                let Some(assets) = &self.buckets[&tag] else {
                    return Ok(None);
                };
                let asset = assets.get(&name);
                let reserved = asset.is_some_and(|v| v["state"] == "starter" && v["size"] == 0);
                if !descend(reserved, asset.is_some(), assets.len()) {
                    return Ok(self.buckets[&tag].as_ref().and_then(|b| b.get(&name)));
                }
            }
            Err("generation bucket address exhausted".into())
        }
        fn checked(asset: &Value, digest: &str, expected: u64) -> Option<u64> {
            let id = asset["id"].as_u64()?;
            immutable(
                asset["state"] == "uploaded",
                asset["digest"] == format!("sha256:{digest}"),
                id,
                asset["size"].as_u64()?,
                expected,
            )
            .then_some(id)
        }
        fn confirm(&mut self, sizes: &Volumes) -> Result<Volumes> {
            let mut confirmed = Volumes::new();
            for (digest, &size) in sizes {
                let Some(asset) = self.locate(digest, false)? else {
                    continue;
                };
                Self::checked(asset, digest, size).ok_or("changed generation volume")?;
                confirmed.insert(digest.clone(), size);
            }
            Ok(confirmed)
        }
        fn publisher(&mut self, run: &str, attempt: &str) -> Result<Value> {
            let path = format!("actions/runs/{run}/attempts/{attempt}");
            if let Some(record) = self.runs.get(&path) {
                return Ok(record.clone());
            }
            let record = optional(&path)?.ok_or("missing checkpoint publisher")?;
            self.runs.insert(path, record.clone());
            Ok(record)
        }
        fn receipt(&mut self, metadata: &Value) -> Result<Option<Value>> {
            let digest = metadata["digest"]
                .as_str()
                .ok_or("missing receipt address")?;
            let Some(asset) = self.locate(digest, true)? else {
                return Ok(None);
            };
            let Some(size) = asset["size"].as_u64().filter(|s| index_length(*s)) else {
                return Ok(None);
            };
            let Some(id) = Self::checked(asset, digest, size) else {
                return Ok(None);
            };
            let out = api(&format!("releases/assets/{id}"))
                .args(["-H", "Accept: application/octet-stream"])
                .output()?;
            if !out.status.success() {
                if String::from_utf8_lossy(&out.stderr).contains("(HTTP 404)") {
                    return Ok(None);
                }
                return Err("generation index download failed".into());
            }
            if out.stdout.len() as u64 != size {
                return Ok(None);
            }
            crate::legacy_receipt::runtime::read_index(metadata, &out.stdout, |r, a| {
                self.publisher(r, a)
            })
        }
    }
    fn descriptor(row: &Value, prefix: &str, wanted: &BTreeSet<&str>) -> Option<Value> {
        let digest = row["name"].as_str()?.strip_prefix(prefix)?;
        let source = row["target"]["target"]["oid"].as_str()?;
        if !lowercase_hex(digest.as_bytes(), 64) || !lowercase_hex(source.as_bytes(), 40) {
            return None;
        }
        let keys: Vec<String> = serde_json::from_str(row["target"]["message"].as_str()?).ok()?;
        if keys.iter().any(|k| !lowercase_hex(k.as_bytes(), 64))
            || !keys.iter().any(|k| wanted.contains(k.as_str()))
        {
            return None;
        }
        Some(json!({"digest":digest,"source":source,"advertised":keys}))
    }
    fn page(prefix: &str, cursor: Option<&str>) -> Result<Value> {
        const QUERY: &str = r#"query($prefix:String!, $cursor:String){repository(owner:"the-omega-institute", name:"trureturing"){refs(refPrefix:"refs/tags/",query:$prefix,first:100,after:$cursor){nodes{name target{... on Tag{message target{oid}}}} pageInfo{endCursor hasNextPage}}}}"#;
        let mut cmd = gh();
        cmd.args([
            "api",
            "graphql",
            "-f",
            &format!("query={QUERY}"),
            "-f",
            &format!("prefix={prefix}"),
        ]);
        if let Some(c) = cursor {
            cmd.args(["-f", &format!("cursor={c}")]);
        }
        let out = cmd.output()?;
        if !out.status.success() {
            return Err("failed to list generation checkpoint tags".into());
        }
        let mut body: Value = serde_json::from_slice(&out.stdout)?;
        if body
            .get("errors")
            .is_some_and(|e| !e.is_null() && e.as_array().is_none_or(|a| !a.is_empty()))
        {
            return Err("generation checkpoint query failed".into());
        }
        Ok(body["data"]["repository"]["refs"].take())
    }
    pub(crate) fn discover(mut req: Value) -> Result<Value> {
        let domain = req["domain"]
            .as_str()
            .filter(|s| lowercase_hex(s.as_bytes(), 64))
            .ok_or("invalid checkpoint domain")?;
        let prefix = format!("lean-checkpoint-v1-{domain}-");
        let mut remote = Remote::default();
        let mut snapshots = Vec::new();
        let wanted = req["targets"]
            .as_object()
            .ok_or("missing compiler targets")?
            .values()
            .map(|row| {
                row["key"]
                    .as_str()
                    .filter(|k| lowercase_hex(k.as_bytes(), 64))
                    .ok_or("invalid target key")
            })
            .collect::<std::result::Result<BTreeSet<_>, _>>()?;
        if !wanted.is_empty() {
            let mut cursor = None::<String>;
            let mut seen = BTreeSet::new();
            loop {
                let refs = page(&prefix, cursor.as_deref())?;
                for row in refs["nodes"].as_array().ok_or("missing ref list")? {
                    if let Some(meta) = descriptor(row, &prefix, &wanted) {
                        if let Some(index) = remote.receipt(&meta)? {
                            snapshots.push(index)
                        }
                    }
                }
                let info = &refs["pageInfo"];
                if !info["hasNextPage"].as_bool().ok_or("missing pagination")? {
                    break;
                }
                let after = info["endCursor"]
                    .as_str()
                    .filter(|s| !s.is_empty())
                    .ok_or("missing cursor")?;
                if !seen.insert(after.to_owned()) {
                    return Err("repeated checkpoint cursor".into());
                }
                cursor = Some(after.to_owned());
            }
        }
        req["snapshots"] = Value::Array(snapshots);
        req["confirmed"] = json!({});
        crate::compiler_legacy::runtime::select(serde_json::from_value(req)?, |sizes| {
            remote.confirm(sizes)
        })
    }
    pub fn run(path: &OsStr) -> ExitCode {
        let exec = || -> Result<Value> { discover(serde_json::from_slice(&fs::read(path)?)?) };
        match exec() {
            Ok(result) => {
                println!("{result}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("discover historical checkpoints: {e}");
                ExitCode::FAILURE
            }
        }
    }
}
