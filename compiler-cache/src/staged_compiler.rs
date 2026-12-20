#![cfg_attr(verus_keep_ghost, allow(dead_code))]

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn report_wire_reader() -> &'static str {
    concat!(
        "import sys\nif sys.path[:1] == ['']:\n    del sys.path[0]\n",
        include_str!("python_json_wire.py"),
        "\nwrite_report_wire(sys.argv[1])\n"
    )
}

#[cfg(verus_keep_ghost)]
macro_rules! verus_exec {
    ($($tokens:tt)*) => { verus! { $($tokens)* } };
}
#[cfg(not(verus_keep_ghost))]
macro_rules! verus_exec {
    ($( $(#[$attr:meta])* fn $name:ident($($arg:ident : $ty:ty),* $(,)?) -> ($res:ident : $ret:ty)
        ensures $spec:expr, $body:block )*) => {
        $( $(#[$attr])* fn $name($($arg: $ty),*) -> $ret $body )*
    };
}

#[cfg_attr(verus_keep_ghost, verus_spec(canonical => ensures
    canonical.is_some() == (success && stdout@.len() > 0),
    canonical.is_some() ==> canonical.unwrap()@ == stdout@,
))]
fn report_wire_bytes(success: bool, stdout: &[u8]) -> Option<&[u8]> {
    if success && !stdout.is_empty() {
        Some(stdout)
    } else {
        None
    }
}

verus_exec! {
    fn same_index_asset(
        selected_id: u64, current_id: u64, selected_size: u64, current_size: u64,
        same_digest: bool, both_uploaded: bool,
    ) -> (accepted: bool)
        ensures accepted == (0 < selected_id && selected_id == current_id
            && 0 < selected_size && selected_size <= 134217728 && selected_size == current_size
            && same_digest && both_uploaded),
    {
        selected_id > 0 && selected_id == current_id
            && selected_size > 0 && selected_size <= 134217728 && selected_size == current_size
            && same_digest && both_uploaded
    }

    fn index_matches(actual: u64, expected: u64, digest_matches: bool) -> (accepted: bool)
        ensures accepted == (0 < expected && expected <= 134217728 && actual == expected && digest_matches),
    {
        expected > 0 && expected <= 134217728 && actual == expected && digest_matches
    }

    fn needs_ascii_escape(codepoint: u32) -> (escape: bool)
        ensures escape == (codepoint >= 0x7f),
    {
        codepoint >= 0x7f
    }

    fn candidate(candidate_uploaded: bool, index_uploaded: bool) -> (selected: u8)
        ensures
            ((selected == 1) == candidate_uploaded)
                && ((selected == 2) == (!candidate_uploaded && index_uploaded))
                && ((selected == 0) == (!candidate_uploaded && !index_uploaded)),
    {
        if candidate_uploaded { 1 } else if index_uploaded { 2 } else { 0 }
    }

    fn plan_gate(kind: bool, versions: bool, headers: bool) -> (failure: u8)
        ensures
            ((failure == 1) == !kind)
                && ((failure == 2) == (kind && !versions))
                && ((failure == 3) == (kind && versions && !headers))
                && ((failure == 0) == (kind && versions && headers)),
    {
        if !kind { 1 } else if !versions { 2 } else if !headers { 3 } else { 0 }
    }

    fn imports_admitted(coherent: bool, verified: bool) -> (accepted: bool)
        ensures accepted == (!coherent || verified),
    {
        !coherent || verified
    }

    fn group_matches(members_match: bool, fingerprint_matches: bool) -> (accepted: bool)
        ensures accepted == (members_match && fingerprint_matches),
    {
        members_match && fingerprint_matches
    }

    fn receipt_matches(group: bool, assembly: bool, report: bool, key: bool) -> (accepted: bool)
        ensures accepted == (group && assembly && (!report || key)),
    {
        group && assembly && (!report || key)
    }

    fn reusable_layout(compiler: bool, report: bool, historical: bool, addressed: bool, schema: bool) -> (accepted: bool)
        ensures accepted == (schema && addressed && (compiler || (report && !historical))),
    {
        schema && addressed && (compiler || (report && !historical))
    }

}

#[cfg_attr(verus_keep_ghost, verus_spec(status => ensures
    (status == 0) == !present,
    (status == 1) == (present && uploaded && same_size && same_digest),
    (status == 2) == (present && !(uploaded && same_size && same_digest))
))]
pub(crate) fn confirmation(
    present: bool,
    uploaded: bool,
    same_size: bool,
    same_digest: bool,
) -> u8 {
    if !present {
        0
    } else if uploaded && same_size && same_digest {
        1
    } else {
        2
    }
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::module_promotion::runtime::Scratch;
    use crate::publication_policy::addressed_tag;
    use crate::release_catalog::runtime::Catalog;
    use crate::sparse_manifest::runtime::decode;
    use serde_json::{Map, Value, json};
    use sha2::{Digest, Sha256};
    use std::collections::BTreeMap;
    use std::env;
    use std::error::Error;
    use std::ffi::OsString;
    use std::fs::{File, OpenOptions};
    use std::io::{self, Read, Write};
    use std::path::Path;
    use std::process::{Command, ExitCode};

    const SCHEMA: &str = "lean-module-shards-v1";
    const CANDIDATE: &str = "candidate-index.json";
    const INDEX: &str = "index.json";
    const MAX_INDEX: u64 = 128 * 1024 * 1024;

    #[test]
    fn cache_and_release_require_exact_bounded_index_bytes() {
        assert!(index_matches(1, 1, true));
        assert!(index_matches(MAX_INDEX, MAX_INDEX, true));
        assert!(!index_matches(0, 0, true));
        assert!(!index_matches(MAX_INDEX + 1, MAX_INDEX + 1, true));
        assert!(!index_matches(1, 2, true));
        assert!(!index_matches(2, 1, true));
        assert!(!index_matches(1, 1, false));
    }
    const SHARD_MISMATCH: &str = "staged module shards differ from indexed targets";
    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    fn bounded_read(path: &Path) -> Result<Vec<u8>> {
        let mut bytes = Vec::new();
        File::open(path)?
            .take(MAX_INDEX + 1)
            .read_to_end(&mut bytes)?;
        if bytes.len() as u64 > MAX_INDEX {
            return Err("generation index exceeds size limit".into());
        }
        Ok(bytes)
    }

    struct Observer<'a> {
        root: &'a Path,
        github: Catalog<'a>,
        catalogs: BTreeMap<String, Map<String, Value>>,
        transient_catalog: Map<String, Value>,
    }

    impl<'a> Observer<'a> {
        fn start(root: &'a Path) -> Result<Self> {
            Ok(Self {
                root,
                github: Catalog::start(root)?,
                catalogs: BTreeMap::new(),
                transient_catalog: Map::new(),
            })
        }

        fn catalog(&mut self, tag: &str) -> Result<&Map<String, Value>> {
            if self.catalogs.contains_key(tag) {
                return Ok(&self.catalogs[tag]);
            }
            let release = self.github.lookup(tag)?;
            let mut assets = Map::new();
            if !release.is_null() {
                if release["tag_name"] != tag || release["draft"] != false {
                    return Err(format!("unexpected module Release: {tag}").into());
                }
                for asset in release["assets"]
                    .as_array()
                    .ok_or("invalid module Release assets")?
                {
                    assets.insert(field(asset, "name")?.into(), asset.clone());
                }
            }
            if truthy(&release["prerelease"]) {
                self.transient_catalog = assets;
                return Ok(&self.transient_catalog);
            }
            Ok(self.catalogs.entry(tag.into()).or_insert(assets))
        }

        fn cached(&self, key: &str, digest: &str) -> Result<Option<Vec<u8>>> {
            let stage = Scratch::named(
                &env::temp_dir(),
                &format!("staged-{}", uuid::Uuid::new_v4()),
            )?;
            let path = stage.0.join("index.json");
            let output = crate::operation_budget::output_until(
                Command::new("node")
                    .current_dir(self.root)
                    .args([
                        ".github/actions/lean-cache-shards/run.mjs",
                        "module-get",
                        key,
                        digest,
                    ])
                    .arg(&path),
                self.github.deadline(),
            )?;
            io::stderr().write_all(&output.stdout)?;
            io::stderr().write_all(&output.stderr)?;
            match output.status.code() {
                Some(0) if path.symlink_metadata()?.is_file() => Ok(Some(bounded_read(&path)?)),
                Some(0 | 4) => Ok(None),
                _ => Err(output.status.to_string().into()),
            }
        }

        fn index(&self, tag: &str, asset: &Value, digest: &str) -> Result<Value> {
            let size = asset["size"].as_u64().ok_or("invalid index size")?;
            let matches = |bytes: &[u8]| {
                index_matches(
                    bytes.len() as u64,
                    size,
                    format!("{:x}", Sha256::digest(bytes)) == digest,
                )
            };
            if env::var_os("LEAN_MODULE_ACTIONS_CACHE").as_deref() == Some("1".as_ref()) {
                let key = format!(
                    "lean-module-index-{}",
                    tag.trim_start_matches("lean-modules-")
                );
                match self.cached(&key, digest) {
                    Ok(Some(bytes)) if matches(&bytes) => return decode(&bytes),
                    Ok(_) => {}
                    Err(error) => eprintln!("Actions cache get unavailable for {key}: {error}"),
                }
            }
            let bytes = self.github.download(tag, asset)?;
            if !matches(&bytes) {
                return Err("Release asset readback differs from metadata".into());
            }
            decode(&bytes)
        }
    }

    fn field<'a>(row: &'a Value, key: &str) -> Result<&'a str> {
        row[key]
            .as_str()
            .ok_or_else(|| format!("missing or invalid {key}").into())
    }

    fn source(tag: &str) -> Option<&str> {
        let source = tag.strip_prefix("lean-modules-")?.get(..40)?;
        addressed_tag(
            format!("lean-modules-{source}").as_bytes(),
            source.as_bytes(),
            false,
        )
        .then_some(source)
    }

    fn shard_tag(tag: &str) -> bool {
        if source(tag).is_none() {
            return false;
        }
        let suffix = &tag[53..];
        suffix.is_empty()
            || suffix.strip_prefix("-part-").is_some_and(|part| {
                !part.starts_with('0')
                    && part != "1"
                    && !part.is_empty()
                    && part.bytes().all(|byte| byte.is_ascii_digit())
            })
    }

    fn uploaded(asset: Option<&Value>) -> bool {
        asset.is_some_and(|asset| asset["state"] == "uploaded")
    }

    fn digest(asset: &Value) -> Option<&str> {
        let raw = asset["digest"].as_str()?;
        let digest = raw.strip_prefix("sha256:").unwrap_or(raw);
        (digest.len() == 64
            && digest
                .bytes()
                .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte)))
        .then_some(digest)
    }

    fn write_output(name: &str, value: &str) -> Result<()> {
        let output = env::var_os("GITHUB_OUTPUT").ok_or("missing GITHUB_OUTPUT")?;
        let mut file = OpenOptions::new().create(true).append(true).open(output)?;
        writeln!(file, "{name}={value}")?;
        Ok(())
    }

    fn check(observer: &mut Observer, plan: &Value) -> Result<bool> {
        if plan["kind"] != "compiler" {
            return Err("expected a compiler publication plan".into());
        }
        let tag = field(plan, "version")?;
        let source = source(tag)
            .filter(|_| tag.len() == 53)
            .ok_or("invalid staged module version")?;
        let catalog = observer.catalog(tag)?;
        let name = match candidate(
            uploaded(catalog.get(CANDIDATE)),
            uploaded(catalog.get(INDEX)),
        ) {
            1 => CANDIDATE,
            2 => INDEX,
            _ => return Ok(false),
        };
        // A prerelease catalog is fetched again and can replace the selected asset.
        let selected = catalog[name].clone();
        const CHANGED: &str = "staged index asset changed during lookup";
        let asset = observer.catalog(tag)?.get(name).cloned().ok_or(CHANGED)?;
        let address = digest(&asset).ok_or_else(|| format!("incomplete Release asset: {name}"))?;
        if !same_index_asset(
            selected["id"].as_u64().unwrap_or(0),
            asset["id"].as_u64().unwrap_or(0),
            selected["size"].as_u64().unwrap_or(0),
            asset["size"].as_u64().unwrap_or(0),
            digest(&selected) == Some(address),
            uploaded(Some(&selected)) && uploaded(Some(&asset)),
        ) {
            return Err(CHANGED.into());
        }
        let index = observer.index(tag, &asset, address)?;
        if index["schema"] != SCHEMA
            || index["version"] != tag
            || index["source"] != source
            || index.get("kind").is_some_and(|kind| kind != "compiler")
        {
            return Err("module index identity differs from its version".into());
        }
        if env::var_os("GITHUB_OUTPUT").is_some_and(|output| !output.is_empty()) {
            write_output("candidate_sha256", address)?;
        }
        check_plan(plan, &index)?;
        confirm_shards(observer, index["shards"].as_object().unwrap())
    }

    fn truthy(value: &Value) -> bool {
        match value {
            Value::Null | Value::Bool(false) => false,
            Value::Number(number) => number.as_f64() != Some(0.0),
            Value::String(text) => !text.is_empty(),
            Value::Array(items) => !items.is_empty(),
            Value::Object(fields) => !fields.is_empty(),
            Value::Bool(true) => true,
        }
    }

    pub(crate) fn matches_plan(row: &Value, shard: &Value, report: bool) -> bool {
        receipt_matches(
            group_matches(
                row["members"] == shard["members"],
                row["fingerprint"] == shard["fingerprint"],
            ),
            shard.get("assembly").is_none() || row["assembly"] == shard["assembly"],
            report,
            shard["key"].is_string() && row["key"] == shard["key"],
        )
    }

    pub(crate) fn assemble(plan: &Value, partials: &Value) -> Result<Vec<u8>> {
        if truthy(&plan["historical_index"]) {
            return Err("historical compiler index unavailable".into());
        }
        let report = plan["kind"] == "report";
        let planned = plan["shards"].as_object().ok_or("invalid planned shards")?;
        let inherited = plan["inherited"]
            .as_object()
            .ok_or("invalid inherited receipts")?;
        let partials = partials.as_object().ok_or("invalid partial receipts")?;
        let mut rows = Map::new();
        let mut missing = Vec::new();
        for (name, shard) in planned {
            let row = [inherited, partials]
                .into_iter()
                .filter_map(|source| source.get(name))
                .find(|row| matches_plan(row, shard, report));
            if let Some(row) = row {
                rows.insert(name.clone(), row.clone());
            } else {
                missing.push(name);
            }
        }
        if let Some(first) = missing.first() {
            return Err(format!(
                "{} planned shards unavailable, including {first}",
                missing.len()
            )
            .into());
        }
        let mut index = json!({"shards":rows});
        for key in [
            "schema",
            "source",
            "version",
            "mathlib",
            "targets",
            "kind",
            "compiler_version",
            "combined_report_version",
        ] {
            if let Some(value) = plan.get(key) {
                index[key] = value.clone();
            }
        }
        let dag = &plan["compiler_dag"];
        if !report {
            if let Some(environment) = dag.get("environment") {
                index["compiler_environment"] = environment.clone();
            }
        }
        if truthy(&dag["coherent"]) {
            index["compiler_imports_verified"] = json!(1);
        }
        check_plan(plan, &index)?;
        Ok(wire_json(&index)?.into_bytes())
    }

    pub fn module_index(args: &[OsString], reuse: bool) -> ExitCode {
        fn execute(args: &[OsString], reuse: bool) -> Result<()> {
            let [plan, path] = args else {
                return Err(if reuse {
                    "usage: reuse-module-index PLAN INDEX"
                } else {
                    "usage: assemble-module-index PLAN PARTIALS"
                }
                .into());
            };
            let plan: Value = serde_json::from_slice(&std::fs::read(plan)?)?;
            let report = plan["kind"] == "report";
            let addressed = addressed_tag(
                field(&plan, "version")?.as_bytes(),
                field(&plan, "source")?.as_bytes(),
                report,
            );
            if !reusable_layout(
                plan["kind"] == "compiler",
                report,
                truthy(&plan["historical_index"]),
                addressed,
                plan["schema"] == SCHEMA,
            ) {
                return Err("invalid staged publication plan identity".into());
            }
            let bytes = std::fs::read(path)?;
            let data: Value = serde_json::from_slice(&bytes)?;
            let bytes = if reuse {
                check_plan(&plan, &data)?;
                bytes
            } else {
                assemble(&plan, &data)?
            };
            io::stdout().lock().write_all(&bytes)?;
            Ok(())
        }
        match execute(args, reuse) {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("{error}");
                ExitCode::FAILURE
            }
        }
    }

    pub(crate) fn check_plan(plan: &Value, index: &Value) -> Result<()> {
        let expected_kind = if truthy(&plan["historical_index"]) {
            &Value::Null
        } else {
            &plan["kind"]
        };
        let targets = index["targets"]
            .as_object()
            .ok_or("invalid indexed targets")?;
        let planned = plan["targets"]
            .as_object()
            .ok_or("invalid planned targets")?;
        match plan_gate(
            &index["kind"] == expected_kind,
            ["compiler_version", "combined_report_version"]
                .iter()
                .all(|field| index[*field] == plan[*field]),
            ["schema", "source", "version", "mathlib"]
                .iter()
                .all(|field| !plan[*field].is_null() && index[*field] == plan[*field])
                && targets.keys().eq(planned.keys()),
        ) {
            1 => return Err("staged module publication kind differs from plan".into()),
            2 => return Err("staged publication input version differs from plan".into()),
            3 => return Err("staged module index differs from publication plan".into()),
            _ => {}
        }
        let mut members: BTreeMap<&str, Vec<(&str, &Value)>> = BTreeMap::new();
        for (name, row) in targets {
            let mut input = row.as_object().ok_or("invalid indexed target")?.clone();
            input.insert("shard".into(), json!(field(&planned[name], "shard")?));
            if Value::Object(input) != planned[name] {
                return Err(
                    format!("staged module inputs differ from publication plan: {name}").into(),
                );
            }
            members.entry(field(row, "shard")?).or_default().push((
                name,
                row.get("key")
                    .filter(|v| !v.is_null())
                    .ok_or("missing target key")?,
            ));
        }
        let shards = index["shards"].as_object().ok_or(SHARD_MISMATCH)?;
        if !members
            .keys()
            .copied()
            .eq(shards.keys().map(String::as_str))
        {
            return Err(SHARD_MISMATCH.into());
        }
        for (group, row) in shards {
            let members = &members[group.as_str()];
            let names: Vec<_> = members.iter().map(|(name, _)| name).collect();
            let domain = if index["kind"].is_null() {
                json!(SCHEMA)
            } else {
                json!([SCHEMA, index["kind"]])
            };
            let address = fingerprint(&json!([domain, plan["mathlib"], members]))?;
            if !group_matches(
                row["members"] == json!(names),
                row["fingerprint"] == address,
            ) {
                return Err(SHARD_MISMATCH.into());
            }
        }
        let verified = index["compiler_imports_verified"].as_f64() == Some(1.0)
            || index["compiler_imports_verified"] == true;
        if !imports_admitted(truthy(&plan["compiler_dag"]["coherent"]), verified) {
            return Err(
                "existing immutable compiler index has no verified import selection".into(),
            );
        }
        Ok(())
    }

    // Python's compact JSON encodes non-ASCII scalars as UTF-16 escape sequences.
    pub(crate) fn wire_json(value: &Value) -> Result<String> {
        let serialized = serde_json::to_string(value)?;
        let mut encoded = String::with_capacity(serialized.len());
        for character in serialized.chars() {
            if needs_ascii_escape(character as u32) {
                use std::fmt::Write;
                for word in character.encode_utf16(&mut [0; 2]) {
                    write!(encoded, "\\u{word:04x}")?;
                }
            } else {
                encoded.push(character);
            }
        }
        Ok(encoded)
    }

    pub(crate) fn fingerprint(value: &Value) -> Result<String> {
        Ok(format!("{:x}", Sha256::digest(wire_json(value)?)))
    }

    fn write_report_index_digest(args: &[OsString]) -> Result<()> {
        let [path] = args else {
            return Err("usage: trureturing-compiler-publication report-index-digest INDEX".into());
        };
        // Use the standard library codec with the caller's text and integer settings.
        let decoded = Command::new("python3")
            .args(["-S", "-B", "-c", report_wire_reader()])
            .arg(path)
            .env_remove("PYTHONPATH")
            .output()?;
        let canonical =
            report_wire_bytes(decoded.status.success(), &decoded.stdout).ok_or_else(|| {
                format!(
                    "JSON codec returned no usable bytes ({}): {}",
                    decoded.status,
                    String::from_utf8_lossy(&decoded.stderr).trim_end()
                )
            })?;
        writeln!(
            io::stdout().lock(),
            "sha256={:x}",
            Sha256::digest(canonical)
        )?;
        Ok(())
    }

    pub fn report_index_digest(args: &[OsString]) -> ExitCode {
        match write_report_index_digest(args) {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("report index digest: {error}");
                ExitCode::FAILURE
            }
        }
    }

    fn confirm_shards(observer: &mut Observer, shards: &Map<String, Value>) -> Result<bool> {
        let mut unconfirmed = Vec::new();
        for row in shards.values() {
            let owner = field(row, "version")?;
            if !shard_tag(owner) {
                return Err("invalid module cache release tag".into());
            }
            let name = field(row, "asset")?;
            let catalog = observer.catalog(owner)?;
            let asset = catalog.get(name);
            let status = confirmation(
                asset.is_some(),
                uploaded(asset),
                asset.is_some_and(|asset| asset["size"] == row["bytes"]),
                asset.is_some_and(|asset| {
                    row["sha256"]
                        .as_str()
                        .is_some_and(|sha| asset["digest"] == format!("sha256:{sha}"))
                }),
            );
            if status != 1 {
                unconfirmed.push((owner, name));
            }
        }
        for (owner, name) in &unconfirmed {
            if observer.catalog(owner)?.contains_key(*name) {
                return Err(
                    format!("compiler shard conflicts with the staged index: {name}").into(),
                );
            }
        }
        Ok(unconfirmed.is_empty())
    }

    pub fn run(args: &[OsString]) -> ExitCode {
        fn execute(args: &[OsString]) -> Result<()> {
            let [repository, root, plan_arg, path] = args else {
                return Err("usage: check-staged-compiler --repository ROOT --plan PLAN".into());
            };
            if repository != "--repository" || plan_arg != "--plan" {
                return Err("usage: check-staged-compiler --repository ROOT --plan PLAN".into());
            }
            let mut observer = Observer::start(Path::new(root))?;
            let plan = decode(&bounded_read(Path::new(path))?)?;
            let complete = check(&mut observer, &plan)?;
            write_output("staged_complete", if complete { "true" } else { "false" })
        }

        match execute(args) {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("{error}");
                ExitCode::FAILURE
            }
        }
    }
}
