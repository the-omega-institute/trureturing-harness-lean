//! Final transfer of a protected, verified module index.
use crate::publication_policy::{equal_bytes, lowercase_hex};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (repository@ == "the-omega-institute/trureturing".spec_bytes() && workflow)
))]
fn writer(repository: &[u8], workflow: bool) -> bool {
    workflow && equal_bytes(repository, "the-omega-institute/trureturing".as_bytes())
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok ==> expected@ == calculated@ && expected@ == advertised@ && expected@.len() == 64,
    ok ==> forall|i: int| 0 <= i < 64 ==>
       (('0' as u8) <= (#[trigger] expected@[i]) <= ('9' as u8) || ('a' as u8) <= expected@[i] <= ('f' as u8))
))]
fn verified_digest(expected: &[u8], calculated: &[u8], advertised: &[u8]) -> bool {
    lowercase_hex(expected, 64)
        && equal_bytes(expected, calculated)
        && equal_bytes(expected, advertised)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (!report || (compiler_matches && (!has_previous || old_is_base || new_is_base)))
))]
fn history(
    report: bool,
    compiler_matches: bool,
    has_previous: bool,
    old_is_base: bool,
    new_is_base: bool,
) -> bool {
    !report || (compiler_matches && (!has_previous || old_is_base || new_is_base))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (forall|i:int| 0 <= i < statuses@.len() ==> (#[trigger] statuses@[i]) == 1)
))]
fn all_confirmed(statuses: &[u8]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= statuses.len(),
            forall|j:int| 0 <= j < i ==> (#[trigger] statuses@[j]) == 1,
        decreases statuses.len() - i
    ))]
    while i < statuses.len() {
        if statuses[i] != 1 {
            return false;
        }
        i += 1;
    }
    true
}

enum Transfer {
    Upload,
    Recover,
    ReadBack,
    Conflict,
}

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action is Upload) == !present,
    (action is Recover) == (present && named && starter && empty && !retried),
    (action is ReadBack) == (present && named && !starter && uploaded && identical),
    (action is Conflict) == (present && (!named || if starter { !empty || retried } else { !uploaded || !identical }))
))]
fn transfer(
    present: bool,
    named: bool,
    starter: bool,
    empty: bool,
    retried: bool,
    uploaded: bool,
    identical: bool,
) -> Transfer {
    if !present {
        Transfer::Upload
    } else if !named {
        Transfer::Conflict
    } else if starter && empty && !retried {
        Transfer::Recover
    } else if !starter && uploaded && identical {
        Transfer::ReadBack
    } else {
        Transfer::Conflict
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (read_back@ == verified@ && read_back@.len() > 0 && metadata_matches && verified_label)
))]
fn accepted(
    read_back: &[u8],
    verified: &[u8],
    metadata_matches: bool,
    verified_label: bool,
) -> bool {
    !read_back.is_empty() && equal_bytes(read_back, verified) && metadata_matches && verified_label
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (uploaded && exact_metadata && fingerprint@.len() == 64 && label@ == fingerprint@
        && forall|i:int| 0 <= i < 64 ==>
        (('0' as u8) <= (#[trigger] fingerprint@[i]) <= ('9' as u8)
         || ('a' as u8) <= fingerprint@[i] <= ('f' as u8)))
))]
fn temporary_label(label: &[u8], fingerprint: &[u8], uploaded: bool, exact_metadata: bool) -> bool {
    uploaded && exact_metadata && lowercase_hex(fingerprint, 64) && equal_bytes(label, fingerprint)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (local && layout && stored@ == calculated@ && stored@ == label@)
))]
fn split_matches(
    local: bool,
    layout: bool,
    stored: &[u8],
    calculated: &[u8],
    label: &[u8],
) -> bool {
    local && layout && equal_bytes(stored, calculated) && equal_bytes(stored, label)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (same_identity && same_content && no_label)
))]
fn cleared(same_identity: bool, same_content: bool, no_label: bool) -> bool {
    same_identity && same_content && no_label
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::module_publication::runtime::check_publisher;
    use crate::publication_policy::{
        Release, addressed_tag, commit_id, release_matches, verified_index,
    };
    use crate::staged_compiler::confirmation;
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env,
        error::Error,
        ffi::OsString,
        fs,
        path::PathBuf,
        process::{Command, ExitCode, Output},
    };

    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    const REPO: &str = "the-omega-institute/trureturing";
    const FINAL: &str = "index.json";
    const CANDIDATE: &str = "candidate-index.json";
    const LIMIT: u64 = 128 * 1024 * 1024;

    fn checked(out: Output) -> Result<Vec<u8>> {
        if !out.status.success() {
            return Err(format!(
                "publication transport {}: {}",
                out.status,
                String::from_utf8_lossy(&out.stderr)
            )
            .into());
        }
        Ok(out.stdout)
    }

    fn gh() -> Command {
        let mut command = Command::new("gh");
        command
            .env("GH_HOST", "github.com")
            .env("GH_PROMPT_DISABLED", "1");
        command
    }

    fn api(path: &str) -> Command {
        let mut cmd = gh();
        cmd.args([
            "api",
            "--allow-escape-sequences",
            &format!("repos/{REPO}/{path}"),
        ]);
        cmd
    }

    fn optional(path: &str) -> Result<Option<Value>> {
        let out = api(path).output()?;
        if !out.status.success() && String::from_utf8_lossy(&out.stderr).contains("(HTTP 404)") {
            return Ok(None);
        }
        Ok(Some(serde_json::from_slice(&checked(out)?)?))
    }

    fn get(path: &str) -> Result<Value> {
        optional(path)?.ok_or_else(|| format!("missing {path}").into())
    }

    fn field<'a>(row: &'a Value, key: &str) -> Result<&'a str> {
        row[key]
            .as_str()
            .ok_or_else(|| format!("invalid {key}").into())
    }

    fn identifier(row: &Value) -> Result<u64> {
        row["id"]
            .as_u64()
            .filter(|n| *n != 0)
            .ok_or_else(|| "invalid GitHub id".into())
    }

    fn assets(release: &Value) -> Result<BTreeMap<&str, &Value>> {
        let mut output = BTreeMap::new();
        for item in release["assets"]
            .as_array()
            .ok_or("missing release assets")?
        {
            if output.insert(field(item, "name")?, item).is_some() {
                return Err("duplicate release asset".into());
            }
        }
        Ok(output)
    }

    fn sha(data: &[u8]) -> String {
        format!("{:x}", Sha256::digest(data))
    }

    fn read_bytes(asset: &Value) -> Result<Vec<u8>> {
        let size = asset["size"]
            .as_u64()
            .filter(|n| (1..=LIMIT).contains(n))
            .ok_or("invalid index size")?;
        if asset["state"] != "uploaded" {
            return Err("incomplete release asset".into());
        }
        let data = checked(
            api(&format!("releases/assets/{}", identifier(asset)?))
                .args(["-H", "Accept: application/octet-stream"])
                .output()?,
        )?;
        if data.len() as u64 != size || asset["digest"] != format!("sha256:{}", sha(&data)) {
            return Err("Release asset readback differs from metadata".into());
        }
        Ok(data)
    }

    fn regular(release: &Value, tag: &str) -> bool {
        release["tag_name"] == tag && release["draft"] == false && release["prerelease"] == false
    }

    fn shard_owner(tag: &str, report: bool) -> bool {
        let root = if let Some((root, n)) = tag.split_once("-part-") {
            if n.is_empty()
                || !n.bytes().all(|b| b.is_ascii_digit())
                || n.starts_with('0')
                || n == "1"
            {
                return false;
            }
            root
        } else {
            tag
        };
        root.get(13..53)
            .is_some_and(|source| addressed_tag(root.as_bytes(), source.as_bytes(), report))
    }

    fn check_shards(
        index: &Value,
        primary: &Value,
        report: bool,
        audit: bool,
    ) -> Result<BTreeMap<u64, Value>> {
        let mut pending = BTreeMap::new();
        let mut groups: BTreeMap<&str, Vec<&Value>> = BTreeMap::new();
        for row in index["shards"]
            .as_object()
            .ok_or("missing index shards")?
            .values()
        {
            let owner = field(row, "version")?;
            if !shard_owner(owner, report) {
                return Err("invalid module cache release tag".into());
            }
            groups.entry(owner).or_default().push(row);
        }
        let mut statuses = Vec::new();
        for (owner, rows) in groups {
            let other;
            let release = if owner == field(index, "version")? {
                primary
            } else {
                other = get(&format!("releases/tags/{owner}"))?;
                if !regular(&other, owner) {
                    return Err("invalid shard owner".into());
                }
                &other
            };
            let catalog = assets(release)?;
            for row in rows {
                let digest = field(row, "sha256")?;
                let size = row["bytes"].as_u64().ok_or("invalid shard size")?;
                let asset = catalog.get(field(row, "asset")?);
                let status = confirmation(
                    asset.is_some(),
                    asset.is_some_and(|a| a["state"] == "uploaded"),
                    asset.is_some_and(|a| a["size"] == size),
                    lowercase_hex(digest.as_bytes(), 64)
                        && asset.is_some_and(|a| a["digest"] == format!("sha256:{digest}")),
                );
                statuses.push(status);
                if !audit && status == 1 {
                    let asset = asset.unwrap();
                    if temporary_label(
                        label(asset).as_bytes(),
                        field(row, "fingerprint")?.as_bytes(),
                        asset["state"] == "uploaded",
                        status == 1,
                    ) {
                        pending.insert(identifier(asset)?, (*asset).clone());
                    }
                }
            }
            if !audit && owner != field(index, "version")? {
                collect_splits(index, release, &mut pending)?;
            }
        }
        if !all_confirmed(&statuses) {
            return Err("staged module index references an unavailable shard".into());
        }
        if !audit {
            collect_splits(index, primary, &mut pending)?;
        }
        Ok(pending)
    }

    fn label(asset: &Value) -> &str {
        asset["label"].as_str().unwrap_or_default()
    }

    fn collect_splits(
        index: &Value,
        release: &Value,
        pending: &mut BTreeMap<u64, Value>,
    ) -> Result<()> {
        let owner = field(release, "tag_name")?;
        let root = field(index, "version")?;
        let local = owner == root
            || owner
                .strip_prefix(root)
                .is_some_and(|s| s.starts_with("-part-"));
        if !local {
            return Ok(());
        }
        for (name, asset) in assets(release)? {
            let Some(key) = name
                .strip_prefix("split-")
                .and_then(|s| s.strip_suffix(".json"))
            else {
                continue;
            };
            if !temporary_label(
                label(asset).as_bytes(),
                key.as_bytes(),
                asset["state"] == "uploaded",
                asset["size"]
                    .as_u64()
                    .is_some_and(|n| (1..=LIMIT).contains(&n)),
            ) {
                continue;
            }
            let data: Value = serde_json::from_slice(&read_bytes(asset)?)?;
            let Some(layout) = data["layout"].as_object() else {
                continue;
            };
            let matches = !layout.is_empty()
                && layout
                    .iter()
                    .all(|(k, v)| v.is_array() && index["shards"][k]["members"] == *v);
            if !matches {
                continue;
            }
            let mut members = Vec::new();
            for part in layout.values() {
                for name in part.as_array().unwrap() {
                    let name = name.as_str().ok_or("invalid split member")?;
                    members.push((name, field(&index["targets"][name], "key")?));
                }
            }
            members.sort_unstable();
            // A split describes the original group, independent of the report kind.
            let calculated = crate::staged_compiler::runtime::fingerprint(&json!([
                index["schema"],
                index["mathlib"],
                members
            ]))?;
            if split_matches(
                local,
                matches,
                data["fingerprint"].as_str().unwrap_or_default().as_bytes(),
                calculated.as_bytes(),
                key.as_bytes(),
            ) {
                pending.insert(identifier(asset)?, asset.clone());
            }
        }
        Ok(())
    }

    fn clear_labels(pending: BTreeMap<u64, Value>) -> Result<()> {
        for (id, asset) in pending {
            let path = format!("releases/assets/{id}");
            // A different publisher may already have completed or replaced this label.
            let current = get(&path)?;
            let unchanged = |item: &Value| {
                ["id", "name", "size", "digest", "state"]
                    .iter()
                    .all(|key| item[*key] == asset[*key])
            };
            if !unchanged(&current) {
                return Err("release asset changed before label removal".into());
            }
            if current["label"] != asset["label"] {
                continue;
            }
            let updated: Value = serde_json::from_slice(&checked(
                api(&path).args(["-X", "PATCH", "-f", "label="]).output()?,
            )?)?;
            if !cleared(
                identifier(&updated)? == id,
                unchanged(&updated),
                matches!(updated.get("label"), Some(Value::Null)) || updated["label"] == "",
            ) {
                return Err("cleared label response differs from the release asset".into());
            }
        }
        Ok(())
    }

    struct Scratch(PathBuf);
    impl Scratch {
        fn new() -> Result<Self> {
            let path =
                env::temp_dir().join(format!("lean-module-promotion-{}", std::process::id()));
            fs::create_dir(&path)?;
            Ok(Self(path))
        }
        fn git(&self, args: &[&str]) -> Result<String> {
            let output = Command::new("git")
                .current_dir(&self.0)
                .env_remove("GIT_DIR")
                .env_remove("GIT_WORK_TREE")
                .args(args)
                .output()?;
            Ok(String::from_utf8(checked(output)?)?)
        }
    }
    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn report_accepted(tag: &str, source: &str) -> Result<bool> {
        let Some(release) = optional(&format!("releases/tags/{tag}"))? else {
            return Ok(false);
        };
        if !regular(&release, tag) {
            return Ok(false);
        }
        let catalog = assets(&release)?;
        let Some(index) = catalog.get(FINAL).filter(|a| a["state"] == "uploaded") else {
            return Ok(false);
        };
        let hash = field(index, "digest")?;
        if !hash
            .strip_prefix("sha256:")
            .is_some_and(|s| lowercase_hex(s.as_bytes(), 64))
            || !index["size"]
                .as_u64()
                .is_some_and(|n| (1..=LIMIT).contains(&n))
        {
            return Err("invalid module index metadata".into());
        }
        if let Some(marker) = catalog
            .get("published.json")
            .filter(|a| a["state"] == "uploaded")
        {
            let record = serde_json::to_vec(&json!({"index_digest":hash,"version":tag}))?;
            if marker["digest"] != format!("sha256:{}", sha(&record)) {
                return Err("module promotion differs from release index".into());
            }
            return Ok(true);
        }
        if index["label"] == "verified-report-index" {
            return Ok(true);
        }
        let marker = "heads/lean-modules-published-report";
        let Some(legacy) = optional(&format!("git/ref/{marker}"))? else {
            return Ok(false);
        };
        let commit = field(&legacy["object"], "sha")?;
        if legacy["ref"] != format!("refs/{marker}") || !commit_id(commit.as_bytes()) {
            return Err("invalid published module cache ref".into());
        }
        Ok(commit == source)
    }

    fn previous_report() -> Result<Option<String>> {
        let work = Scratch::new()?;
        let endpoint = format!("https://github.com/{REPO}.git");
        let refs = work.git(&[
            "-c",
            "protocol.version=2",
            "ls-remote",
            "--tags",
            &endpoint,
            "refs/tags/lean-modules-*-report*",
        ])?;
        let mut tags = BTreeSet::new();
        for line in refs.lines() {
            let Some((target, reference)) = line.split_once('\t') else {
                continue;
            };
            let Some(tag) = reference.strip_prefix("refs/tags/") else {
                continue;
            };
            let plain = tag.strip_suffix("^{}").unwrap_or(tag);
            if let Some(source) = plain
                .get(13..53)
                .filter(|s| addressed_tag(plain.as_bytes(), s.as_bytes(), true))
            {
                if target != source || tag != plain {
                    return Err("module tag differs from its claimed source".into());
                }
                tags.insert(source);
            }
        }
        if tags.is_empty() {
            return Ok(None);
        }
        let branch = get("branches/dev")?;
        let tip = field(&branch["commit"], "sha")?;
        if branch["protected"] != true || !commit_id(tip.as_bytes()) {
            return Err("module discovery requires protected dev".into());
        }
        work.git(&["init", "--bare", "--quiet"])?;
        let mut depth = 128u64;
        while !tags.is_empty() {
            work.git(&[
                "fetch",
                "--quiet",
                "--no-tags",
                "--filter=tree:0",
                &format!("--depth={depth}"),
                &endpoint,
                tip,
            ])?;
            let parents = work.git(&["rev-list", "--first-parent", tip])?;
            for commit in parents.lines() {
                if tags.remove(commit)
                    && report_accepted(&format!("lean-modules-{commit}-report"), commit)?
                {
                    return Ok(Some(commit.into()));
                }
            }
            let shallow = work.0.join("shallow");
            if !shallow.exists()
                || !fs::read_to_string(shallow)?
                    .lines()
                    .any(|s| Some(s) == parents.lines().last())
            {
                break;
            }
            depth = depth.checked_mul(2).ok_or("history depth overflow")?;
        }
        Ok(None)
    }

    fn report_history(index: &Value, source: &str) -> Result<()> {
        let matches = index["compiler_version"] == format!("lean-modules-{source}");
        if !history(true, matches, false, false, false) {
            return Err("report index differs from its compiler source".into());
        }
        let Some(current) = previous_report()?.filter(|c| c != source) else {
            return Ok(());
        };
        let comparison = get(&format!("compare/{current}...{source}?per_page=1"))?;
        let base = field(&comparison["merge_base_commit"], "sha")?;
        if !history(true, matches, true, base == current, base == source) {
            return Err("divergent report publication".into());
        }
        Ok(())
    }

    fn matches(asset: &Value, data: &[u8], digest: &str) -> bool {
        asset["name"] == FINAL
            && asset["state"] == "uploaded"
            && asset["size"] == data.len()
            && asset["digest"] == digest
    }

    fn upload(tag: &str, data: &[u8]) -> Result<Value> {
        let dir = Scratch::new()?;
        let file = dir.0.join(FINAL);
        fs::write(&file, data)?;
        let out = gh()
            .args(["release", "upload", tag, "-R", REPO])
            .arg(file)
            .output()?;
        // Another finalizer can win the same write. Always check the stored bytes.
        let refreshed = get(&format!("releases/tags/{tag}"))?;
        if !regular(&refreshed, tag) {
            return Err("module release changed during upload".into());
        }
        if let Some(item) = assets(&refreshed)?.get(FINAL) {
            return Ok((*item).clone());
        }
        checked(out)?;
        Err("missing uploaded index".into())
    }

    fn finalize(release: &Value, tag: &str, report: bool, data: &[u8], digest: &str) -> Result<()> {
        let mut stored = assets(release)?.get(FINAL).map(|asset| (*asset).clone());
        let mut recovered = false;
        let mut uploaded = false;
        let mut final_asset = loop {
            let item = stored.as_ref().unwrap_or(&Value::Null);
            match transfer(
                stored.is_some(),
                item["name"] == FINAL,
                item["state"] == "starter",
                item["size"] == 0,
                recovered,
                item["state"] == "uploaded",
                matches(item, data, digest),
            ) {
                Transfer::Upload if !uploaded => {
                    stored = Some(upload(tag, data)?);
                    uploaded = true;
                }
                Transfer::Recover => {
                    checked(
                        api(&format!("releases/assets/{}", identifier(item)?))
                            .args(["-X", "DELETE"])
                            .output()?,
                    )?;
                    recovered = true;
                    uploaded = false;
                    stored = None;
                }
                Transfer::ReadBack => break stored.unwrap(),
                _ => return Err("immutable Release asset conflicts: index.json".into()),
            }
        };
        let readback = read_bytes(&final_asset)?;
        if !equal_bytes(&readback, data) {
            return Err("final index differs from verified input".into());
        }
        let id = identifier(&final_asset)?;
        let label = if report {
            "verified-report-index"
        } else {
            "verified-compiler-index"
        };
        if final_asset["label"] != label {
            final_asset = serde_json::from_slice(&checked(
                api(&format!("releases/assets/{id}"))
                    .args(["-X", "PATCH", "-f", &format!("label={label}")])
                    .output()?,
            )?)?;
        }
        if !accepted(
            &readback,
            data,
            identifier(&final_asset)? == id && matches(&final_asset, data, digest),
            verified_index(
                field(&final_asset, "name")?.as_bytes(),
                field(&final_asset, "label")?.as_bytes(),
                report,
            ),
        ) {
            return Err("acceptance label update did not persist".into());
        }
        Ok(())
    }

    fn execute(args: &[OsString]) -> Result<Value> {
        let (kind, version, audit) = match args {
            [kind, version] => (kind, version, false),
            [opt, kind, version] if opt == "--check-published" => (kind, version, true),
            _ => return Err("expected [--check-published] compiler|report VERSION".into()),
        };
        let kind = kind.to_str().ok_or("invalid publication kind")?;
        let report = match kind {
            "report" => true,
            "compiler" => false,
            _ => return Err("invalid publication kind".into()),
        };
        if !audit
            && !writer(
                env::var("GITHUB_REPOSITORY")?.as_bytes(),
                check_publisher(report).is_ok(),
            )
        {
            return Err(
                "only the protected generation publisher can promote a module index".into(),
            );
        }
        let tag = version.to_str().ok_or("invalid module version")?;
        let source = tag
            .get(13..53)
            .filter(|s| addressed_tag(tag.as_bytes(), s.as_bytes(), report))
            .ok_or("invalid staged module version")?;
        let expected = env::var(format!(
            "LEAN_{}_VERIFIED_INDEX_SHA256",
            kind.to_ascii_uppercase()
        ))?;
        if !lowercase_hex(expected.as_bytes(), 64) {
            return Err("invalid verified index digest".into());
        }
        let release = get(&format!("releases/tags/{tag}"))?;
        let reference = get(&format!("git/ref/tags/{tag}"))?;
        let identity = Release {
            tag: field(&release, "tag_name")?.as_bytes(),
            draft: release["draft"].as_bool().ok_or("missing draft flag")?,
            prerelease: release["prerelease"]
                .as_bool()
                .ok_or("missing prerelease flag")?,
            reference: field(&reference, "ref")?.as_bytes(),
            object_type: field(&reference["object"], "type")?.as_bytes(),
            object_sha: field(&reference["object"], "sha")?.as_bytes(),
        };
        if !release_matches(tag.as_bytes(), source.as_bytes(), &identity) {
            return Err("module tag differs from its claimed source".into());
        }
        let catalog = assets(&release)?;
        let candidate = [CANDIDATE, FINAL]
            .into_iter()
            .filter_map(|name| catalog.get(name))
            .find(|a| a["state"] == "uploaded")
            .ok_or("complete staged module index unavailable")?;
        let data = read_bytes(candidate)?;
        let hash = sha(&data);
        let advertised = field(candidate, "digest")?
            .strip_prefix("sha256:")
            .ok_or("missing asset digest")?;
        if !verified_digest(expected.as_bytes(), hash.as_bytes(), advertised.as_bytes()) {
            return Err(format!("{kind} publication requires the verified index digest").into());
        }
        let index: Value = serde_json::from_slice(&data)?;
        if index["schema"] != "lean-module-shards-v1"
            || index["version"] != tag
            || index["source"] != source
            || index.get("kind").map_or(report, |k| k != kind)
            || !index["targets"].is_object()
        {
            return Err("module index identity differs from its version".into());
        }
        if report {
            report_history(&index, source)?;
        }
        let pending = check_shards(&index, &release, report, audit)?;
        let digest = format!("sha256:{expected}");
        let status = if audit {
            let asset = catalog.get(FINAL).ok_or("missing final index")?;
            let body = read_bytes(asset)?;
            if !accepted(
                &body,
                &data,
                matches(asset, &data, &digest),
                verified_index(
                    field(asset, "name")?.as_bytes(),
                    field(asset, "label")?.as_bytes(),
                    report,
                ),
            ) {
                return Err("published index does not match verified bytes and label".into());
            }
            "verified"
        } else {
            if let Some(item) = catalog.get(FINAL) {
                if !matches!(
                    transfer(
                        true,
                        true,
                        item["state"] == "starter",
                        item["size"] == 0,
                        false,
                        item["state"] == "uploaded",
                        matches(item, &data, &digest)
                    ),
                    Transfer::ReadBack | Transfer::Recover
                ) {
                    return Err("immutable Release asset conflicts: index.json".into());
                }
            }
            if let Some((title, body)) =
                crate::module_page::runtime::update(&index, &release, report)?
            {
                let id = identifier(&release)?;
                let updated: Value = serde_json::from_slice(&checked(
                    api(&format!("releases/{id}"))
                        .args([
                            "-X",
                            "PATCH",
                            "-f",
                            &format!("name={title}"),
                            "-f",
                            &format!("body={body}"),
                        ])
                        .output()?,
                )?)?;
                if identifier(&updated)? != id
                    || updated["tag_name"] != tag
                    || updated["name"] != title
                    || updated["body"] != body
                {
                    return Err("module release page update did not persist".into());
                }
            }
            clear_labels(pending)?;
            // Replace a temporary index fingerprint directly with the acceptance label after readback.
            finalize(&release, tag, report, &data, &digest)?;
            "published"
        };
        Ok(json!({"version":tag,"status":status}))
    }

    pub fn run(args: &[OsString]) -> ExitCode {
        match execute(args) {
            Ok(result) => {
                println!("{result}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("module promotion: {e}");
                ExitCode::FAILURE
            }
        }
    }
}
