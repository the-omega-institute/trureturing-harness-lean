#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Both embeddings belong to the compiled entry's dependency graph.
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn inspector_origin_reader() -> &'static str {
    include_str!("reference_origin.py")
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn cache_shard_reader() -> &'static str {
    include_str!("reference_shard.py")
}

#[cfg_attr(verus_keep_ghost, verus_spec(selected => ensures
    selected == ((typed && typed_left) || (!typed && plain_left > 0)),
))]
fn omit(typed: bool, typed_left: bool, plain_left: usize) -> bool {
    if typed { typed_left } else { plain_left > 0 }
}

#[cfg_attr(verus_keep_ghost, verus_spec(cold => ensures
    cold == (selected == expected && extracted == expected && compiled == 0 && same_members),
))]
fn cold(
    selected: usize,
    extracted: usize,
    expected: usize,
    compiled: usize,
    same_members: bool,
) -> bool {
    selected == expected && extracted == expected && compiled == 0 && same_members
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == if scope == 373 {19usize} else {11usize},
))]
fn omission_count(scope: usize) -> usize {
    if scope == 373 { 19 } else { 11 }
}

#[cfg_attr(verus_keep_ghost, verus_spec(equal => ensures equal == (left@ == right@)))]
fn same_archive(left: &[u8], right: &[u8]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= left.len(), left.len() == right.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] left@[j] == right@[j],
        decreases left.len() - i,
    ))]
    while i < left.len() {
        if left[i] != right[i] {
            return false;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(left@ =~= right@); }
    true
}

#[cfg(not(verus_keep_ghost))]
pub use runtime::run;

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super::{cold, omission_count, omit};
    use serde::Deserialize;
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::collections::{BTreeMap, BTreeSet};
    use std::env;
    use std::error::Error;
    use std::ffi::{OsStr, OsString};
    use std::fs::{self, File};
    use std::io::{self, Write};
    use std::path::{Component, Path, PathBuf};
    use std::process::{Command, Stdio};

    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    type Names = BTreeSet<String>;

    const CASES: [(usize, &str, &str); 3] = [
        (
            218,
            "854c1eac3911ec9a2e0a4dfd5da2082a1a50b90a",
            "dee7c04aa66268434d6f0eaf0038e180b85e3d0f112354d71e549b13b8c35132",
        ),
        (
            219,
            "9ecf1146bd2c24d35006b7901810539f5bb0e84e",
            "3565d9c164ff06e58b7bc80725f8e2607c0ac111be54ea52fa30f13793a42dd3",
        ),
        (
            373,
            "10e12f3e6aaba35d74ffe07bdd32586b50397dd2",
            "b98310c285d4a9b42ff02534bf534508daf574e97cf8e43cc2a7e2718b2bfbe1",
        ),
    ];
    const ISSUER: &str = "3965a19507e1736dfd1a6239cd9b0d0b4c12df32";
    const BUILD: &str = ".lake/build";
    const STATE: &str = "lean-inspector";
    const REPORT: &str = "scoped-lean-report.json";
    const SIDECARS: [&str; 5] = [
        "",
        ".sha256",
        ".input.attestation",
        ".provenance.json",
        ".materials.zip",
    ];
    const ORIGIN_FIELDS: [&str; 2] = ["producer_sources_sha256", "inspector_executable_sha256"];
    const OUTPUTS: [&str; 7] = [
        "reference",
        "local",
        "remote",
        "partial",
        "compiled.json",
        "remote.sha256",
        "partial.sha256",
    ];
    const COMMAND: &str = "usage: trureturing-reference-seed seed REPOSITORY AREA SCOPE WORKSPACE INSPECTOR | reviewed-seed REPOSITORY AREA SCOPE | seed-workspace REPOSITORY AREA SCOPE WORKSPACE INSPECTOR CONTROLLER | audit-pair SCOPE FULL PARTIAL FULL_SHA PARTIAL_SHA | audit-history SCOPE COLD_SAMPLE PARTIAL_SAMPLE";

    #[derive(Deserialize)]
    struct Selection {
        roots: Vec<String>,
        modules: Vec<Source>,
        dependencies: Vec<Source>,
    }

    #[derive(Deserialize, PartialEq, Eq)]
    struct Source {
        module: String,
        source_path: String,
        imports: Vec<String>,
    }

    #[derive(Deserialize)]
    struct Work {
        selected_modules: usize,
        extracted_modules: usize,
        compiled_modules: usize,
        extracted_module_names: Vec<String>,
        compiled_module_names: Vec<String>,
    }

    #[derive(Deserialize)]
    struct Sample {
        scope: usize,
        scenario: String,
        driver: String,
        extracted: Vec<String>,
        compiled_modules: usize,
        restored: usize,
        outputs: BTreeMap<String, String>,
        production_origin: Value,
        semantic_origins_sha256: String,
        source_inputs_sha256: String,
        compiled_sha256: String,
    }

    #[derive(Deserialize)]
    struct Provenance {
        schema: String,
        inputs: Value,
        report_sha256: String,
        module_origins: BTreeMap<String, BTreeMap<String, Value>>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Projection {
        schema: String,
        module: String,
        inputs: Vec<ProjectionInput>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct ProjectionInput {
        #[serde(rename = "type")]
        kind: String,
        owner: String,
        name: String,
    }

    #[derive(Deserialize)]
    struct PackInputs {
        schema: String,
        targets: BTreeMap<String, String>,
        compiler: BTreeMap<String, PathBuf>,
        local: Vec<PathBuf>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Index {
        schema: String,
        kind: String,
        targets: BTreeMap<String, Target>,
        shards: BTreeMap<String, Shard>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Target {
        key: String,
        shard: String,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Shard {
        sha256: String,
        bytes: u64,
        members: Vec<String>,
        module_sizes: BTreeMap<String, u64>,
        artifact_kind: String,
    }

    fn require(holds: bool, message: impl Into<String>) -> Result<()> {
        if holds {
            Ok(())
        } else {
            Err(message.into().into())
        }
    }

    fn sha(bytes: &[u8]) -> String {
        format!("{:x}", Sha256::digest(bytes))
    }

    fn file_sha(path: &Path) -> Result<String> {
        let mut hash = Sha256::new();
        io::copy(&mut File::open(path)?, &mut hash)?;
        Ok(format!("{:x}", hash.finalize()))
    }

    fn hex(value: &str) -> bool {
        value.len() == 64
            && value
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    }

    // The benchmark uses Python's sorted JSON with its default separators.
    // Spacing is part of both the semantic digest and the index digest.
    fn json_bytes(value: &Value, ascii: bool) -> Result<Vec<u8>> {
        fn write(value: &Value, ascii: bool, out: &mut String) -> Result<()> {
            use std::fmt::Write;
            match value {
                Value::Object(entries) => {
                    out.push('{');
                    for (i, (key, value)) in entries.iter().enumerate() {
                        if i > 0 {
                            out.push_str(", ");
                        }
                        write(&json!(key), ascii, out)?;
                        out.push_str(": ");
                        write(value, ascii, out)?;
                    }
                    out.push('}');
                }
                Value::Array(entries) => {
                    out.push('[');
                    for (i, value) in entries.iter().enumerate() {
                        if i > 0 {
                            out.push_str(", ");
                        }
                        write(value, ascii, out)?;
                    }
                    out.push(']');
                }
                Value::String(value) => {
                    let quoted = serde_json::to_string(value)?;
                    for ch in quoted.chars() {
                        if ascii && ch >= '\u{007f}' {
                            for unit in ch.encode_utf16(&mut [0; 2]) {
                                write!(out, "\\u{unit:04x}")?;
                            }
                        } else {
                            out.push(ch);
                        }
                    }
                }
                Value::Number(n) if n.is_f64() => {
                    return Err("non-integer benchmark identity field".into());
                }
                value => out.push_str(&serde_json::to_string(value)?),
            }
            Ok(())
        }

        let mut encoded = String::new();
        write(value, ascii, &mut encoded)?;
        Ok(encoded.into_bytes())
    }

    fn save(path: &Path, value: &Value) -> Result<()> {
        let mut bytes = json_bytes(value, true)?;
        bytes.push(b'\n');
        fs::write(path, bytes)?;
        Ok(())
    }

    fn read<T: serde::de::DeserializeOwned>(path: &Path) -> Result<T> {
        Ok(serde_json::from_reader(io::BufReader::new(File::open(
            path,
        )?))?)
    }

    fn missing(path: &Path) -> Result<bool> {
        match fs::symlink_metadata(path) {
            Ok(_) => Ok(false),
            Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(true),
            Err(error) => Err(error.into()),
        }
    }

    fn safe_file(root: &Path, relative: &Path) -> Result<PathBuf> {
        let mut path = root.to_path_buf();
        for part in relative.components() {
            let Component::Normal(part) = part else {
                return Err("unsafe report path".into());
            };
            path.push(part);
            require(
                !fs::symlink_metadata(&path)?.is_symlink(),
                format!("symlink at {}", path.display()),
            )?;
        }
        require(path.is_file(), format!("missing file {}", path.display()))?;
        Ok(path)
    }

    fn copy_tree(source: &Path, target: &Path) -> Result<()> {
        fs::create_dir(target)?;
        for entry in fs::read_dir(source)? {
            let entry = entry?;
            let target = target.join(entry.file_name());
            if entry.file_type()?.is_dir() {
                copy_tree(&entry.path(), &target)?;
            } else {
                require(
                    entry.file_type()?.is_file(),
                    format!("unsafe report product {}", entry.path().display()),
                )?;
                fs::copy(entry.path(), target)?;
            }
        }
        Ok(())
    }

    fn case(scope: &OsStr) -> Result<(usize, &'static str, &'static str)> {
        let n: usize = scope.to_str().ok_or(COMMAND)?.parse()?;
        CASES
            .into_iter()
            .find(|row| row.0 == n)
            .ok_or(COMMAND.into())
    }

    fn check_names(names: &Names, scope: usize, digest: &str) -> Result<()> {
        let ordered = names.iter().fold(String::new(), |mut text, name| {
            text.push_str(name);
            text.push('\n');
            text
        });
        require(
            names.len() == scope && sha(ordered.as_bytes()) == digest,
            "membership differs from historical current job",
        )
    }

    fn selection(
        report: &Path,
        scope: usize,
        digest: &str,
        roots: &str,
    ) -> Result<(Names, Vec<String>)> {
        let selected: Selection = read(&report.join("logs/selected-modules.json"))?;
        let members: Names = selected.modules.iter().map(|s| s.module.clone()).collect();
        let dependencies: BTreeMap<_, _> = selected
            .dependencies
            .iter()
            .map(|s| (&s.module, s))
            .collect();
        check_names(&members, scope, digest)?;
        require(
            members.len() == selected.modules.len()
                && selected
                    .roots
                    .iter()
                    .map(String::as_str)
                    .collect::<BTreeSet<_>>()
                    == roots.split_whitespace().collect()
                && dependencies.len() == selected.dependencies.len()
                && selected
                    .modules
                    .iter()
                    .all(|s| dependencies.get(&s.module) == Some(&s)),
            "inconsistent report membership",
        )?;
        let work: Work = read(&report.join("logs/work.json"))?;
        let extracted: Names = work.extracted_module_names.iter().cloned().collect();
        require(
            cold(
                work.selected_modules,
                work.extracted_modules,
                scope,
                work.compiled_modules,
                extracted == members
                    && work.extracted_module_names.len() == scope
                    && work.compiled_module_names.is_empty(),
            ),
            "Lake reference was not cold",
        )?;
        Ok((members, dependencies.into_keys().cloned().collect()))
    }

    fn omissions(members: &Names, typed: &Names, scope: usize) -> Result<Names> {
        let mut typed_left = true;
        let mut plain_left = omission_count(scope) - 1;
        let mut omitted = Names::new();
        for name in members {
            let is_typed = typed.contains(name);
            if omit(is_typed, typed_left, plain_left) {
                omitted.insert(name.clone());
                if is_typed {
                    typed_left = false;
                } else {
                    plain_left -= 1;
                }
            }
        }
        require(
            !typed_left && plain_left == 0,
            "fixed omissions require a typed module and enough plain modules",
        )?;
        Ok(omitted)
    }

    fn origin_readout(executable: &Path, root: &Path, directory: &Path) -> Result<Value> {
        let output = Command::new("python3")
            .args(["-I", "-B", "-c", super::inspector_origin_reader()])
            .current_dir(root)
            .arg(directory)
            .arg(root)
            .arg(executable)
            .stderr(Stdio::inherit())
            .output()?;
        require(
            output.status.success(),
            format!("Inspector production origin: {}", output.status),
        )?;
        Ok(serde_json::from_slice(&output.stdout)?)
    }

    fn reference(
        report_dir: &Path,
        names: &Names,
        scope: usize,
        expected_origin: Value,
    ) -> Result<(Names, Value)> {
        let mut outputs = BTreeMap::new();
        for suffix in SIDECARS {
            let name = format!("{REPORT}{suffix}");
            outputs.insert(suffix, file_sha(&safe_file(report_dir, Path::new(&name))?)?);
        }
        let provenance: Provenance = read(&report_dir.join(format!("{REPORT}.provenance.json")))?;
        require(
            provenance.schema == "stratalint-scoped-lean-report-provenance-v1"
                && provenance.report_sha256 == outputs[""]
                && provenance.module_origins.keys().eq(names),
            "scoped provenance does not bind the report and complete membership",
        )?;
        require(
            expected_origin
                .as_object()
                .is_some_and(|row| row.len() == ORIGIN_FIELDS.len())
                && ORIGIN_FIELDS
                    .iter()
                    .all(|field| expected_origin[*field].as_str().is_some_and(hex)),
            "invalid Inspector origin readout",
        )?;
        let mut origins = BTreeMap::new();
        let mut typed = Names::new();
        for (name, mut row) in provenance.module_origins {
            for field in ORIGIN_FIELDS {
                require(
                    row.remove(field).as_ref() == Some(&expected_origin[field]),
                    format!("reference provenance differs from compiled producer for {name}"),
                )?;
            }
            require(
                row.get("module").and_then(Value::as_str) == Some(&name)
                    && row
                        .get("report_sha256")
                        .and_then(Value::as_str)
                        .is_some_and(hex),
                format!("invalid report origin for {name}"),
            )?;
            let projection: Projection = serde_json::from_value(
                row.get("input_projection")
                    .ok_or("missing input projection")?
                    .clone(),
            )?;
            let mut labels = BTreeSet::new();
            require(
                projection.schema == "stratalint-judge-input-projection-v1"
                    && projection.module == name
                    && projection.inputs.iter().all(|entry| {
                        matches!(
                            entry.kind.strip_prefix("LeanInformationAudit.Contract."),
                            Some("Registration" | "TemplateEnrollment" | "RootCatalog" | "Seal")
                        ) && entry.owner == name
                            && !entry.name.is_empty()
                            && labels.insert(&entry.name)
                    }),
                format!("invalid input projection for {name}"),
            )?;
            if !projection.inputs.is_empty() {
                typed.insert(name.clone());
            }
            origins.insert(name, row);
        }
        let omitted = omissions(names, &typed, scope)?;
        let value = json!({
            "names": names, "omitted": omitted, "outputs": outputs, "production_origin": expected_origin,
            "semantic_origins_sha256": sha(&json_bytes(&json!(origins), false)?),
            "source_inputs_sha256": sha(&json_bytes(&provenance.inputs, false)?)
        });
        Ok((omitted, value))
    }

    // The historical worktrees ignore tools/. The report workspace installs the
    // registered Inspector inputs there before the issuer computes shard keys.
    fn workspace_inputs(root: &Path, workspace: &Path) -> Result<BTreeMap<String, PathBuf>> {
        let package = workspace.parent().ok_or("missing workspace directory")?;
        let manifest = fs::read_to_string(safe_file(package, Path::new("runtime-files.txt"))?)?;
        let independent_interface = root
            .join(".config/mise/conf.d/reg-interface.toml")
            .is_file();
        let mut files = BTreeMap::new();
        for name in manifest.lines() {
            let relative = Path::new(name);
            let inspector = relative.starts_with("tools/lean-inspector")
                || relative.starts_with("tools/lean-inspector-reg")
                || (!independent_interface
                    && relative.starts_with("tools/lean-inspector-interface"));
            if !inspector {
                continue;
            }
            let installed = safe_file(root, relative)?;
            let source = safe_file(package, relative)?;
            require(
                file_sha(&installed)? == file_sha(&source)?,
                format!("activated Inspector input differs from its published workspace: {name}"),
            )?;
            require(
                files.insert(name.to_owned(), installed).is_none(),
                "duplicate workspace input",
            )?;
        }
        require(
            files.contains_key("tools/lean-inspector/Inspector.lean"),
            "missing Inspector workspace sources",
        )?;
        Ok(files)
    }

    #[cfg(test)]
    #[test]
    fn binds_git_ignored_inspector_sources_to_the_installed_workspace() {
        let directory = env::temp_dir().join(format!("reference-workspace-{}", std::process::id()));
        fs::create_dir(&directory).unwrap();
        let package = directory.join("issued");
        let checkout = directory.join("historical");
        let name = "tools/lean-inspector/Inspector.lean";
        for root in [&package, &checkout] {
            fs::create_dir_all(root.join("tools/lean-inspector")).unwrap();
            fs::write(root.join(name), b"import Lean\n").unwrap();
        }
        fs::write(package.join("runtime-files.txt"), format!("{name}\n")).unwrap();
        fs::write(checkout.join(".gitignore"), b"/tools/\n").unwrap();
        assert!(
            Command::new("git")
                .current_dir(&checkout)
                .args(["init", "-q"])
                .status()
                .unwrap()
                .success()
        );
        let listed = Command::new("git")
            .current_dir(&checkout)
            .args([
                "ls-files",
                "--cached",
                "--others",
                "--exclude-standard",
                "--",
                "tools/lean-inspector",
            ])
            .output()
            .unwrap();
        assert!(listed.status.success() && listed.stdout.is_empty());
        let workspace = package.join("trureturing-compiled-judge-runtime");
        let expected = BTreeMap::from([(name.to_owned(), checkout.join(name))]);
        assert_eq!(workspace_inputs(&checkout, &workspace).unwrap(), expected);
        fs::write(checkout.join(name), b"import Lake\n").unwrap();
        assert!(workspace_inputs(&checkout, &workspace).is_err());
        fs::remove_file(checkout.join(name)).unwrap();
        assert!(workspace_inputs(&checkout, &workspace).is_err());
        fs::copy(package.join(name), checkout.join(name)).unwrap();
        assert_eq!(workspace_inputs(&checkout, &workspace).unwrap(), expected);
        fs::remove_dir_all(directory).unwrap();
    }

    fn reader<T: serde::de::DeserializeOwned>(
        package: &Path,
        root: &Path,
        workspace: Option<&Workspace>,
        request: &Value,
    ) -> Result<T> {
        let mut command = Command::new("python3");
        if let Some(workspace) = workspace {
            command
                .env("COMPILER_CACHE_UTILITY_READER", workspace.utility()?)
                .env(
                    "COMPILER_CACHE_INSPECTOR_INPUTS",
                    serde_json::to_string(&workspace_inputs(root, &workspace.reporter)?)?,
                );
        }
        let mut child = command
            .current_dir(root)
            .args(["-I", "-B", "-c", super::cache_shard_reader()])
            .arg(package)
            .arg(root)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let sent = child
            .stdin
            .take()
            .ok_or("missing reader stdin")?
            .write_all(&serde_json::to_vec(request)?);
        let output = child.wait_with_output()?;
        require(
            output.status.success(),
            format!("issued report shard reader: {}", output.status),
        )?;
        sent?;
        Ok(serde_json::from_slice(&output.stdout)?)
    }

    fn check_index(dir: &Path, anchor: &str) -> Result<Index> {
        let path = dir.join("index.json");
        require(
            hex(anchor) && file_sha(&path)? == anchor,
            "downloaded index changed",
        )?;
        let index: Index = read(&path)?;
        require(
            index.schema == "lean-module-shards-v1"
                && index.kind == "report"
                && index.shards.len() == 1,
            "unexpected benchmark index schema",
        )?;
        let shard = index.shards.get("scope").ok_or("missing scope shard")?;
        require(
            shard.artifact_kind == "report"
                && shard.members.iter().eq(index.targets.keys())
                && shard.module_sizes.keys().eq(index.targets.keys())
                && shard.module_sizes.values().all(|v| *v > 0)
                && index
                    .targets
                    .values()
                    .all(|target| target.shard == "scope" && hex(&target.key)),
            "shard descriptor does not cover the indexed report targets",
        )?;
        let archive = dir.join("report.tar.gz");
        require(
            shard.bytes > 0
                && fs::metadata(&archive)?.len() == shard.bytes
                && hex(&shard.sha256)
                && file_sha(&archive)? == shard.sha256,
            "shard archive differs from its descriptor",
        )?;
        Ok(index)
    }

    fn audit_pair(
        scope: usize,
        digest: &str,
        full: &Path,
        partial: &Path,
        anchors: [&str; 2],
    ) -> Result<Names> {
        let full = check_index(full, anchors[0])?;
        let partial = check_index(partial, anchors[1])?;
        let names = full.targets.keys().cloned().collect();
        check_names(&names, scope, digest)?;
        require(
            partial.targets.len() == scope - omission_count(scope)
                && partial.targets.iter().all(|(name, target)| {
                    full.targets.get(name).is_some_and(|f| f.key == target.key)
                }),
            "partial shard is not the required subset of the full shard",
        )?;
        Ok(full
            .targets
            .into_keys()
            .filter(|name| !partial.targets.contains_key(name))
            .collect())
    }

    fn audit_history(
        scope: usize,
        digest: &str,
        cold_path: &Path,
        partial_path: &Path,
    ) -> Result<Value> {
        let base: Sample = read(cold_path)?;
        let partial: Sample = read(partial_path)?;
        let members: Names = base.extracted.iter().cloned().collect();
        let omitted: Names = partial.extracted.iter().cloned().collect();
        check_names(&members, scope, digest)?;
        require(
            base.scope == scope
                && partial.scope == scope
                && base.scenario == "cold"
                && partial.scenario == "partial"
                && base.driver == "lake"
                && partial.driver == "lake"
                && cold(
                    scope,
                    base.extracted.len(),
                    scope,
                    base.compiled_modules,
                    true,
                )
                && base.restored == 0
                && partial.compiled_modules == 0
                && omitted.len() == omission_count(scope)
                && omitted.len() == partial.extracted.len()
                && omitted.is_subset(&members)
                && partial.restored == scope - omitted.len()
                && base.outputs == partial.outputs
                && base.production_origin == partial.production_origin
                && base.semantic_origins_sha256 == partial.semantic_origins_sha256
                && base.source_inputs_sha256 == partial.source_inputs_sha256
                && base.compiled_sha256 == partial.compiled_sha256,
            "historical Lake samples differ in membership, compilation or report identities",
        )?;
        Ok(
            json!({"scope": scope, "members_sha256": digest, "omitted": omitted,
            "compiled_sha256": base.compiled_sha256, "semantic_origins_sha256": base.semantic_origins_sha256,
            "source_inputs_sha256": base.source_inputs_sha256, "production_origin": base.production_origin}),
        )
    }

    struct Workspace {
        reporter: PathBuf,
        inspector: PathBuf,
    }

    impl Workspace {
        fn utility(&self) -> Result<PathBuf> {
            Ok(self
                .reporter
                .parent()
                .ok_or("missing workspace directory")?
                .join("managed/StrataLint.Lean.dll"))
        }
    }

    #[derive(Deserialize)]
    struct ArchivePin {
        sha256: String,
    }

    fn reviewed_archive(root: &Path) -> Result<()> {
        let pin: ArchivePin = read(&safe_file(root, Path::new("Meta/tools-release.json"))?)?;
        let installed = fs::read_to_string(safe_file(root, Path::new("tools/.release-sha256"))?)?;
        require(
            hex(&pin.sha256)
                && super::same_archive(pin.sha256.as_bytes(), installed.trim().as_bytes()),
            "installed tools differ from pin",
        )
    }

    fn assemble(
        root: &Path,
        stage: &Path,
        workspace: Option<&Workspace>,
        package: &Path,
        scope: usize,
        digest: &str,
        roots: &str,
    ) -> Result<()> {
        let report = stage.join("reference");
        fs::create_dir(&report)?;
        let (mut command, inspector) = match workspace {
            Some(ws) => {
                let inspector = ws.inspector.parent().ok_or("missing Inspector directory")?;
                let path = env::join_paths(
                    std::iter::once(inspector.to_owned())
                        .chain(env::split_paths(&env::var_os("PATH").unwrap_or_default())),
                )?;
                let mut reporter = Command::new(&ws.reporter);
                reporter
                    .arg("--host-root")
                    .arg(root)
                    .args(["report", roots])
                    .env("PATH", path)
                    .env("STRATALINT_LEAN_PRODUCER_DLL", ws.utility()?);
                (reporter, inspector.to_owned())
            }
            None => {
                let mut make = Command::new("make");
                make.arg("lean-report-scoped")
                    .arg(format!("LEAN_TARGETS={roots}"));
                (make, root.join("tools/lean-inspector"))
            }
        };
        let status = command
            .current_dir(root)
            .env("STRATALINT_SCOPED_REPORT_DRIVER", "lake")
            .env("LEAN_REPORT", report.join(REPORT))
            .env("STRATALINT_LEAN_REPORT_LOG_DIR", report.join("logs"))
            .status()?;
        require(
            status.success(),
            format!("scoped Lake reporter exited {status}"),
        )?;
        let (names, dependencies) = selection(&report, scope, digest, roots)?;
        let build = root.join(BUILD);
        let state = build.join(STATE);
        let executable = safe_file(
            &build,
            Path::new("lean-inspector/producer/bin/reportInspector"),
        )?;
        let expected_origin = origin_readout(&executable, root, &inspector)?;
        require(
            expected_origin["inspector_executable_sha256"].as_str()
                == Some(&file_sha(&executable)?),
            "Inspector readout does not bind the live reportInspector",
        )?;
        let (omitted, evidence) = reference(&report, &names, scope, expected_origin)?;

        let local = stage.join("local");
        fs::create_dir(&local)?;
        let remote = stage.join("remote");
        let partial = stage.join("partial");
        fs::create_dir(&remote)?;
        fs::create_dir(&partial)?;
        let kept: Names = names.difference(&omitted).cloned().collect();
        let (inputs, full_descriptor, partial_descriptor): (PackInputs, Value, Value) = reader(
            package,
            root,
            workspace,
            &json!({
                "members": names, "dependencies": dependencies,
                "full": remote.join("report.tar.gz"),
                "partial": partial.join("report.tar.gz"), "kept": kept,
            }),
        )?;
        require(
            inputs.schema == "lean-module-shards-v1"
                && inputs.targets.keys().eq(&names)
                && inputs.compiler.keys().eq(&dependencies)
                && inputs.local.len() == names.len() * 3,
            "incomplete issuer inventory",
        )?;
        let mut compiler = BTreeMap::new();
        for relative in inputs.compiler.into_values() {
            safe_file(&build, &relative)?;
            for suffix in ["", ".private", ".server"] {
                let part = PathBuf::from(format!(
                    "{}{suffix}",
                    relative.to_str().ok_or("non-UTF-8 compiler path")?
                ));
                if suffix.is_empty() || !missing(&build.join(&part))? {
                    let path = safe_file(&build, &part)?;
                    compiler.insert(Path::new(BUILD).join(part), file_sha(&path)?);
                }
            }
        }
        for relative in inputs.local {
            let target = local.join(relative.file_name().ok_or("missing report product name")?);
            require(missing(&target)?, "duplicate report product")?;
            fs::copy(safe_file(&build, &relative)?, target)?;
        }
        for name in ["judge-inputs", "report-candidates"] {
            let source = state.join(name);
            if !missing(&source)? {
                require(
                    fs::symlink_metadata(&source)?.is_dir(),
                    "unsafe report state",
                )?;
                copy_tree(&source, &local.join(name))?;
            }
        }
        save(&stage.join("compiled.json"), &json!(compiler))?;
        save(&stage.join("reference.json"), &evidence)?;
        for (scenario, directory, members, descriptor) in [
            ("remote", &remote, &names, full_descriptor),
            ("partial", &partial, &kept, partial_descriptor),
        ] {
            let targets: BTreeMap<_, _> = members
                .iter()
                .map(|name| (name, json!({"key": inputs.targets[name], "shard": "scope"})))
                .collect();
            let index = directory.join("index.json");
            save(
                &index,
                &json!({"schema": inputs.schema, "kind": "report", "shards": {"scope": descriptor}, "targets": targets}),
            )?;
            fs::write(stage.join(format!("{scenario}.sha256")), file_sha(&index)?)?;
        }
        let full_sha = fs::read_to_string(stage.join("remote.sha256"))?;
        let partial_sha = fs::read_to_string(stage.join("partial.sha256"))?;
        require(
            audit_pair(scope, digest, &remote, &partial, [&full_sha, &partial_sha])? == omitted,
            "packed selection differs from verified omissions",
        )
    }

    const COLD_STATE: [&str; 6] = [
        "modules",
        "judge-inputs",
        "inputs",
        "report-candidates",
        "module-inputs.json",
        "report-format",
    ];

    fn seed(
        root: &Path,
        area: &Path,
        (scope, head, digest): (usize, &str, &str),
        workspace: Option<(&Path, &Path)>,
    ) -> Result<()> {
        let root = root.canonicalize()?;
        let area = area.canonicalize()?;
        let (workspace, package) = match workspace {
            Some((reporter, inspector)) => {
                require(
                    missing(&root.join("Meta/tools-release.json"))?,
                    "ordinary seed requires the independent workspace",
                )?;
                let workspace = Workspace {
                    reporter: reporter.canonicalize()?,
                    inspector: inspector.canonicalize()?,
                };
                let package = env::current_exe()?
                    .parent()
                    .ok_or("missing package directory")?
                    .join("../lib/lake-seed")
                    .join(ISSUER)
                    .canonicalize()?;
                (Some(workspace), package)
            }
            None => {
                reviewed_archive(&root)?;
                (None, root.clone())
            }
        };
        let commit = Command::new("git")
            .arg("-C")
            .arg(&root)
            .args(["rev-parse", "HEAD"])
            .output()?;
        require(
            commit.status.success() && std::str::from_utf8(&commit.stdout)?.trim() == head,
            "incorrect historical checkout",
        )?;
        let roots = fs::read_to_string(area.join("targets"))?;
        let state = root.join(BUILD).join(STATE);
        require(
            state.canonicalize()? == state && state.is_dir(),
            "unsafe or missing prepared report state",
        )?;
        let stage = area.join(".reference-seed");
        fs::create_dir(&stage)?;
        let backup = state.join(".reference-seed-backup");
        if let Err(error) = fs::create_dir(&backup) {
            fs::remove_dir(&stage)?;
            return Err(error.into());
        }
        let mut moved = Vec::new();
        let mut cold_started = false;
        let mut installed = Vec::new();
        // reference.json is the last visible entry and marks a complete seed.
        let result = (|| {
            for name in OUTPUTS.into_iter().chain(["reference.json"]) {
                require(
                    missing(&area.join(name))?,
                    format!("benchmark output already exists: {name}"),
                )?;
            }
            for name in COLD_STATE {
                let path = state.join(name);
                if !missing(&path)? {
                    fs::rename(path, backup.join(name))?;
                    moved.push(name);
                }
            }
            cold_started = true;
            assemble(
                &root,
                &stage,
                workspace.as_ref(),
                &package,
                scope,
                digest,
                roots.trim(),
            )?;
            for name in OUTPUTS.into_iter().chain(["reference.json"]) {
                require(
                    missing(&area.join(name))?,
                    format!("benchmark output already exists: {name}"),
                )?;
                fs::rename(stage.join(name), area.join(name))?;
                installed.push(name);
            }
            Ok(())
        })();
        if result.is_err() {
            for name in installed.into_iter().rev() {
                fs::rename(area.join(name), stage.join(name))?;
            }
            if cold_started {
                for name in COLD_STATE {
                    let path = state.join(name);
                    if !missing(&path)? {
                        let new = backup.join("new");
                        fs::create_dir_all(&new)?;
                        fs::rename(path, new.join(name))?;
                    }
                }
            }
            for name in moved {
                fs::rename(backup.join(name), state.join(name))?;
            }
        }
        fs::remove_dir_all(backup)?;
        fs::remove_dir_all(stage)?;
        result
    }

    #[test]
    fn reviewed_seed_checks_archive_then_rolls_back_failed_make() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let root = temp.path().canonicalize()?;
        let state = root.join(BUILD).join(STATE);
        let area = root.join("bench");
        fs::create_dir_all(state.join("modules"))?;
        fs::write(state.join("modules/original"), b"prepared")?;
        fs::create_dir(&area)?;
        fs::write(area.join("targets"), "Example.A Example.B\n")?;
        fs::create_dir(root.join("Meta"))?;
        fs::create_dir(root.join("tools"))?;
        let digest = "a".repeat(64);
        save(
            &root.join("Meta/tools-release.json"),
            &json!({"sha256": digest}),
        )?;
        fs::write(root.join("tools/.release-sha256"), "b".repeat(64))?;
        fs::write(
            root.join("Makefile"),
            concat!(
                "lean-report-scoped:\n",
                "\t@test \"$(LEAN_TARGETS)\" = \"Example.A Example.B\"\n",
                "\t@test \"$(STRATALINT_SCOPED_REPORT_DRIVER)\" = lake\n",
                "\t@test ! -e .lake/build/lean-inspector/modules/original\n",
                "\t@mkdir -p .lake/build/lean-inspector/modules\n",
                "\t@touch .lake/build/lean-inspector/modules/incomplete entered-make\n",
                "\t@false\n",
            ),
        )?;
        for args in [
            vec!["init", "-q"],
            vec![
                "-c",
                "user.name=Test",
                "-c",
                "user.email=test@example.org",
                "commit",
                "--allow-empty",
                "-qm",
                "benchmark checkout",
            ],
        ] {
            require(
                Command::new("git")
                    .current_dir(&root)
                    .args(args)
                    .status()?
                    .success(),
                "creating historical checkout failed",
            )?;
        }
        let commit = Command::new("git")
            .current_dir(&root)
            .args(["rev-parse", "HEAD"])
            .output()?;
        let case = (218, std::str::from_utf8(&commit.stdout)?.trim(), CASES[0].2);
        let error = seed(&root, &area, case, None).unwrap_err();
        assert_eq!(error.to_string(), "installed tools differ from pin");
        assert!(missing(&root.join("entered-make"))?);
        fs::write(root.join("tools/.release-sha256"), format!("{digest}\n"))?;
        let error = seed(&root, &area, case, None).unwrap_err();
        assert!(error.to_string().contains("scoped Lake reporter exited"));
        assert!(root.join("entered-make").is_file());
        assert_eq!(fs::read(state.join("modules/original"))?, b"prepared");
        assert!(missing(&state.join("modules/incomplete"))?);
        assert!(missing(&state.join(".reference-seed-backup"))?);
        assert!(missing(&area.join(".reference-seed"))?);
        for name in OUTPUTS.into_iter().chain(["reference.json"]) {
            assert!(missing(&area.join(name))?);
        }
        Ok(())
    }

    fn in_seed_workspace<T>(
        root: &Path,
        area: &Path,
        controller: &Path,
        run: impl FnOnce(&Path) -> Result<T>,
    ) -> Result<T> {
        let root = root.canonicalize()?;
        let config = area.canonicalize()?.join("prepared-lake-config");
        require(
            fs::symlink_metadata(&config)?.is_dir(),
            "expected a directory of prepared Lake configuration",
        )?;
        let controller = controller.canonicalize()?;
        let profile = safe_file(&controller, Path::new("Meta/lean-report-slot/mise.toml"))?;
        let reg_config = controller.join(".config/mise/conf.d");
        require(reg_config.is_dir(), "missing controller Reg profiles")?;
        crate::checkout::with_clean_tools(&root, "lean-report-slot", &profile, || {
            let lake = root.join("tools/lean-inspector-reg/.lake");
            fs::create_dir_all(&lake)?;
            // Lake uses timestamps when checking its compiled configuration.
            let copied = Command::new("cp")
                .args(["-R", "-p"])
                .arg(&config)
                .arg(lake.join("config"))
                .status()?;
            require(
                copied.success(),
                "copying prepared Lake configuration failed",
            )?;
            run(&reg_config)
        })
    }

    #[test]
    fn seed_workspace_restores_local_tools_and_uses_the_prepared_lake_config() -> Result<()> {
        let paths = tempfile::tempdir()?;
        let root = paths.path().canonicalize()?.join("host");
        let control = paths.path().join("controller");
        let area = paths.path().join("bench");
        fs::create_dir_all(root.join("tools"))?;
        fs::create_dir(root.join("Meta"))?;
        require(
            Command::new("git")
                .current_dir(&root)
                .args(["init", "-q"])
                .status()?
                .success(),
            "git init failed",
        )?;
        fs::write(root.join("tools/original"), "tools")?;
        fs::write(root.join("Meta/tools-release.json"), "lock")?;
        fs::create_dir_all(control.join("Meta/lean-report-slot"))?;
        fs::write(control.join("Meta/lean-report-slot/mise.toml"), "slot")?;
        fs::create_dir_all(control.join(".config/mise/conf.d"))?;
        let config = area.join("prepared-lake-config");
        fs::create_dir_all(&config)?;
        let source = config.join("roots.olean");
        fs::write(&source, b"prepared")?;
        let stamp = std::time::UNIX_EPOCH + std::time::Duration::from_secs(100);
        File::options()
            .write(true)
            .open(&source)?
            .set_modified(stamp)?;
        for fail in [true, false] {
            let result = in_seed_workspace(&root, &area, &control, |reg| {
                assert_eq!(reg, control.canonicalize()?.join(".config/mise/conf.d"));
                assert!(missing(&root.join("tools/original"))?);
                assert!(missing(&root.join("Meta/tools-release.json"))?);
                assert_eq!(
                    fs::read(root.join("Meta/lean-report-slot/mise.toml"))?,
                    b"slot"
                );
                let copied = root.join("tools/lean-inspector-reg/.lake/config/roots.olean");
                assert_eq!(fs::read(&copied)?, b"prepared");
                assert_eq!(fs::metadata(copied)?.modified()?, stamp);
                require(!fail, "simulated report error")
            });
            assert_eq!(result.is_err(), fail);
            assert_eq!(fs::read(root.join("tools/original"))?, b"tools");
            assert_eq!(fs::read(root.join("Meta/tools-release.json"))?, b"lock");
            assert!(missing(&root.join("Meta/lean-report-slot"))?);
            assert!(missing(&root.join("tools/lean-inspector-reg"))?);
        }
        require(
            Command::new("git")
                .current_dir(&root)
                .args(["add", "tools/original"])
                .status()?
                .success(),
            "git add failed",
        )?;
        assert!(
            in_seed_workspace(&root, &area, &control, |_| -> Result<()> {
                panic!("tracked tools must be preserved")
            })
            .is_err()
        );
        Ok(())
    }

    pub fn run(args: Vec<OsString>) -> Result<()> {
        match args.as_slice() {
            [op, root, area, scope, workspace, inspector] if op == "seed" => seed(
                Path::new(root),
                Path::new(area),
                case(scope)?,
                Some((Path::new(workspace), Path::new(inspector))),
            ),
            [op, root, area, scope] if op == "reviewed-seed" => {
                seed(Path::new(root), Path::new(area), case(scope)?, None)
            }
            [op, root, area, scope, workspace, inspector, controller] if op == "seed-workspace" => {
                case(scope)?;
                in_seed_workspace(
                    Path::new(root),
                    Path::new(area),
                    Path::new(controller),
                    |config| {
                        let status = Command::new(env::current_exe()?)
                            .arg("seed")
                            .args([root, area, scope, workspace, inspector])
                            .env("TRURETURING_REG_CONFIG_DIR", config)
                            .status()?;
                        require(status.success(), format!("reference seed exited {status}"))
                    },
                )
            }
            [op, scope, full, partial, full_sha, partial_sha] if op == "audit-pair" => {
                let (scope, _, digest) = case(scope)?;
                let omitted = audit_pair(
                    scope,
                    digest,
                    Path::new(full),
                    Path::new(partial),
                    [
                        full_sha.to_str().ok_or(COMMAND)?,
                        partial_sha.to_str().ok_or(COMMAND)?,
                    ],
                )?;
                println!("{}", serde_json::to_string(&omitted)?);
                Ok(())
            }
            [op, scope, cold, partial] if op == "audit-history" => {
                let (scope, _, digest) = case(scope)?;
                println!(
                    "{}",
                    serde_json::to_string(&audit_history(
                        scope,
                        digest,
                        Path::new(cold),
                        Path::new(partial)
                    )?)?
                );
                Ok(())
            }
            _ => Err(COMMAND.into()),
        }
    }
}
