//! Identify a complete legacy Actions seed before consulting its publisher and cache inventory.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn wire_reader() -> &'static str {
    concat!(
        include_str!("python_json_wire.py"),
        "\nwrite_seed_wire(sys.argv[1])\n"
    )
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn identity_wire_reader() -> &'static str {
    concat!(
        include_str!("python_json_wire.py"),
        "\njson.dump(observe_checkout(*sys.argv[1:]), sys.stdout, separators=(',', ':'))\n"
    )
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn plan_wire_reader() -> &'static str {
    concat!(
        include_str!("python_json_wire.py"),
        "\njson.dump(observe_plan(*sys.argv[1:4], sys.argv[4:]), sys.stdout, separators=(',', ':'))\n"
    )
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn install_reader() -> &'static str {
    concat!(
        include_str!("actions_install.py"),
        "\n",
        include_str!("python_json_wire.py"),
        "\nprint(json.dumps(observe_plan(*sys.argv[1:4], sys.argv[4:], install), separators=(',', ':')))\n"
    )
}

/// The complete runtime domain binds the platform, toolchain and schema.
/// The historical address includes every observed field except the added runtime.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.0 == (runtime || common), result.1 == !runtime,
))]
pub fn address_membership(runtime: bool, common: bool) -> (bool, bool) {
    (runtime || common, !runtime)
}

/// Complete recovery skips reports. An explicit scope includes only the extras
/// and groups intersecting the Lake import closure. An empty scope selects nothing.
#[cfg_attr(verus_keep_ghost, verus_spec(selected => ensures selected ==
    ((!scoped && !report) || (scoped && nonempty && (extras || intersects))),
))]
pub fn restore_entry(
    scoped: bool,
    nonempty: bool,
    report: bool,
    extras: bool,
    intersects: bool,
) -> bool {
    (!scoped && !report) || (scoped && nonempty && (extras || intersects))
}

/// A requested all-or-nothing restore may commit only when every selected payload verified.
/// The complete output describes a nonempty, unscoped, fully recovered snapshot.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.0 == (requested && (!required || !missing)),
    result.1 == (requested && complete && !scoped && !missing),
))]
pub fn installation(
    requested: bool,
    required: bool,
    missing: bool,
    complete: bool,
    scoped: bool,
) -> (bool, bool) {
    (
        requested && (!required || !missing),
        requested && complete && !scoped && !missing,
    )
}

/// A seed index may name its immutable snapshot only after all required inventories agree.
#[cfg_attr(verus_keep_ghost, verus_spec(admitted => ensures admitted == (
    complete && owner && entries && fingerprints && sources && coverage
)))]
pub fn complete_seed(
    complete: bool,
    owner: bool,
    entries: bool,
    fingerprints: bool,
    sources: bool,
    coverage: bool,
) -> bool {
    complete && owner && entries && fingerprints && sources && coverage
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed == (digest_matches && 1 <= shards && shards <= 8),
))]
pub fn seed_group(digest_matches: bool, shards: usize) -> bool {
    digest_matches && shards >= 1 && shards <= 8
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed == (1 <= modules && modules <= 4),
))]
pub fn seed_shard(modules: usize) -> bool {
    modules >= 1 && modules <= 4
}

#[cfg(test)]
#[test]
fn scoped_and_unscoped_restore_membership() {
    for (scoped, nonempty, extras, report, intersects, expected) in [
        (false, false, false, false, false, true),
        (false, false, false, true, false, false),
        (false, false, true, false, false, true),
        (true, false, true, false, false, false),
        (true, true, true, false, false, true),
        (true, true, false, false, true, true),
        (true, true, false, false, false, false),
        (true, true, false, true, false, false),
    ] {
        assert_eq!(
            restore_entry(scoped, nonempty, report, extras, intersects),
            expected
        );
    }
}

#[cfg(any(test, verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn seed_fixtures() -> &'static str {
    include_str!("../tests/legacy_seed.py")
}

#[cfg(test)]
#[test]
fn command_layout_sizes_match_seed_policy() {
    let cases: Vec<(Vec<Vec<String>>, bool)> =
        crate::fixture_json(seed_fixtures(), "SEED_LAYOUT_CASES = ");
    for (layout, expected) in cases {
        assert_eq!(
            seed_group(true, layout.len()) && layout.iter().all(|shard| seed_shard(shard.len())),
            expected
        );
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) mod runtime {
    use super::{
        address_membership, complete_seed, identity_wire_reader, installation, plan_wire_reader,
        restore_entry, seed_group, seed_shard, wire_reader,
    };
    use crate::digest;
    use crate::observer_io::{receive, send, wire_json};
    use serde::{Deserialize, Serialize};
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::collections::{BTreeMap, BTreeSet};
    use std::error::Error;
    use std::io::{BufRead, BufReader, Write};
    use std::path::Path;
    use std::process::{Command, ExitCode, Stdio};

    type Fields<T> = BTreeMap<String, T>;

    #[derive(Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    struct Owner {
        commit: String,
        #[serde(rename = "ref")]
        reference: String,
        run: String,
        attempt: String,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Index {
        state: String,
        binding: Binding,
        owner: Owner,
        layout: Fields<(String, Vec<Vec<String>>)>,
        entries: Fields<String>,
        fingerprints: Fields<String>,
        sources: Fields<String>,
        required: Fields<Vec<String>>,
    }

    #[derive(Deserialize)]
    struct Binding {
        canonical: String,
        fields: Option<Fields<String>>,
        has_runtime: bool,
    }

    fn sha(text: &str) -> String {
        format!("{:x}", Sha256::digest(text.as_bytes()))
    }

    #[derive(Serialize)]
    struct Addresses {
        prefix: String,
        snapshot_prefix: String,
        legacy_prefix: Option<String>,
    }

    impl Binding {
        // Live bindings contain strings and nested string maps. Historical
        // records still use the legacy codec for arbitrary JSON values.
        fn from_checkout(value: serde_json::Map<String, Value>) -> Result<Self, Box<dyn Error>> {
            let canonical = wire_json(&Value::Object(value.clone()))?;
            let mut fields = Fields::new();
            for (key, item) in &value {
                let wire = format!("{}:{}", wire_json(&json!(key))?, wire_json(item)?);
                fields.insert(key.clone(), wire);
            }
            Ok(Self {
                canonical,
                has_runtime: fields.contains_key("runtime"),
                fields: Some(fields),
            })
        }

        fn addresses(&self) -> Result<Addresses, Box<dyn Error>> {
            if !self.has_runtime {
                let prefix = format!("lean-shard-index-v1-{}-", sha(&self.canonical));
                return Ok(Addresses {
                    snapshot_prefix: format!("{prefix}snapshot-"),
                    prefix,
                    legacy_prefix: None,
                });
            }
            let fields = self
                .fields
                .as_ref()
                .ok_or("runtime binding must be an object")?;
            let mut domain = Vec::new();
            let mut legacy = Vec::new();
            for (key, wire) in fields {
                let (in_domain, in_legacy) = address_membership(
                    key == "runtime",
                    matches!(key.as_str(), "arch" | "mathlib" | "os" | "schema"),
                );
                if in_domain {
                    domain.push(wire.as_str());
                }
                if in_legacy {
                    legacy.push(wire.as_str());
                }
            }
            if domain.len() != 5 {
                return Err("missing runtime binding field".into());
            }
            let hash_fields = |values: &[&str]| sha(&format!("{{{}}}", values.join(",")));
            let prefix = format!("lean-shard-index-v2-{}-", hash_fields(&domain));
            let historical = hash_fields(&legacy);
            Ok(Addresses {
                snapshot_prefix: format!("{prefix}snapshot-{historical}-"),
                legacy_prefix: Some(format!("lean-shard-index-v1-{historical}-")),
                prefix,
            })
        }
    }

    #[cfg(test)]
    mod checkout_tests {
        use super::*;

        fn compare(binding: Value) {
            let old = Command::new("python3")
                .args([
                    "-I",
                    "-B",
                    "-c",
                    concat!(
                        include_str!("python_json_wire.py"),
                        "\njson.dump(encode_binding(json.loads(sys.argv[1])), sys.stdout)\n"
                    ),
                ])
                .arg(binding.to_string())
                .output()
                .unwrap();
            assert!(
                old.status.success(),
                "{}",
                String::from_utf8_lossy(&old.stderr)
            );
            let expected: Binding = serde_json::from_slice(&old.stdout).unwrap();
            let actual = Binding::from_checkout(binding.as_object().unwrap().clone()).unwrap();
            assert_eq!(actual.canonical, expected.canonical);
            assert_eq!(actual.fields, expected.fields);
            assert_eq!(actual.has_runtime, expected.has_runtime);
            assert_eq!(
                json!(actual.addresses().unwrap()),
                json!(expected.addresses().unwrap())
            );
        }

        #[test]
        fn complete_addresses_match_the_original_field_encoding() {
            compare(json!({
                "runtime": "a", "schema": "lean-actions-shards-v1", "mathlib": "b",
                "os": "macos", "arch": "aarch64", "execution": "c", "config": "d",
            }));
        }

        #[test]
        fn resume_keeps_nested_order_and_python_escaping() {
            compare(json!({
                "verification": {"scenario": "release-none", "run": "001"},
                "producer_resume": "a", "source_commit": "b",
                "\u{00e9}": "\u{7f}\n\u{0000}\u{1f4a1}\"\\",
            }));
        }
    }

    pub(crate) fn checkout_identity(root: &Path, state: &Path) -> Result<String, Box<dyn Error>> {
        #[derive(Deserialize)]
        struct Observation {
            binding: serde_json::Map<String, Value>,
            owner: Owner,
        }
        #[derive(Serialize)]
        struct Identity {
            #[serde(flatten)]
            address: Addresses,
            owner: Owner,
        }
        let output = Command::new("python3")
            .args(["-I", "-B", "-c", identity_wire_reader()])
            .arg(std::env::current_exe()?)
            .arg(root)
            .arg(state)
            .output()?;
        if !output.status.success() {
            return Err(String::from_utf8_lossy(&output.stderr).into_owned().into());
        }
        let observed: Observation = serde_json::from_slice(&output.stdout)?;
        Ok(serde_json::to_string(&Identity {
            address: Binding::from_checkout(observed.binding)?.addresses()?,
            owner: observed.owner,
        })?)
    }

    #[derive(Deserialize)]
    struct PlanInputs {
        entries: Fields<String>,
        layout: Fields<Vec<Vec<String>>>,
        scope: Option<BTreeSet<String>>,
    }
    impl PlanInputs {
        fn select(self) -> Fields<String> {
            let observed = self;
            observed
                .entries
                .into_iter()
                .filter(|(key, _)| {
                    let intersects = observed.scope.as_ref().is_some_and(|scope| {
                        observed
                            .layout
                            .get(key)
                            .into_iter()
                            .flatten()
                            .flatten()
                            .any(|module| scope.contains(module))
                    });
                    restore_entry(
                        observed.scope.is_some(),
                        observed
                            .scope
                            .as_ref()
                            .is_some_and(|scope| !scope.is_empty()),
                        key == "report",
                        key == "extras",
                        intersects,
                    )
                })
                .collect()
        }
    }

    pub(crate) fn checkout_plan(
        root: &Path,
        state: &Path,
        args: &[std::path::PathBuf],
    ) -> Result<std::process::ExitCode, Box<dyn Error>> {
        let output = Command::new("python3")
            .args(["-I", "-B", "-c", plan_wire_reader()])
            .arg(std::env::current_exe()?)
            .arg(root)
            .arg(state)
            .args(args)
            .output()?;
        if !output.status.success() {
            eprint!("{}", String::from_utf8_lossy(&output.stderr));
            return Ok(std::process::ExitCode::from(
                if output.status.code() == Some(2) {
                    2
                } else {
                    1
                },
            ));
        }
        let observed: PlanInputs = serde_json::from_slice(&output.stdout)?;
        let selected = observed.select();
        println!("{}", serde_json::to_string(&selected)?);
        Ok(std::process::ExitCode::SUCCESS)
    }

    fn authorize_install(
        reader: &mut impl BufRead,
        writer: &mut impl Write,
        complete: bool,
    ) -> Result<(Value, Value), Box<dyn Error>> {
        let request = receive(reader)?;
        let observed: PlanInputs = serde_json::from_value(request["plan"].clone())?;
        let scoped = observed.scope.is_some();
        let selected = observed.select();
        let required = request["require_complete"]
            .as_bool()
            .ok_or("missing installation mode")?;
        send(writer, &json!({"entries": selected}))?;
        let staged = receive(reader)?;
        let verified: Fields<Option<String>> = serde_json::from_value(staged["verified"].clone())?;
        if !verified.keys().eq(selected.keys()) {
            return Err("physical shard observations differ from the restore plan".into());
        }
        let mut available = BTreeSet::new();
        let mut missing = BTreeSet::new();
        for (key, digest) in &selected {
            if verified[key].as_ref() == Some(digest) {
                available.insert(digest);
            } else {
                missing.insert(digest);
            }
        }
        let (commit, complete) = installation(
            !selected.is_empty(),
            required,
            !missing.is_empty(),
            complete,
            scoped,
        );
        let count = if commit { available.len() } else { 0 };
        let result = json!({"available":count, "missing":missing, "requested":selected.len(), "complete":complete});
        send(writer, &json!({"install":commit, "result":result}))?;
        let timing = receive(reader)?;
        let receipt = json!({"layer":"shards", "status":"restore", "complete":complete,
                             "restored":count, "missing":missing.len(), "requested":selected.len(),
                             "extract_seconds":timing["extract_seconds"], "install_seconds":timing["install_seconds"]});
        Ok((result, receipt))
    }

    pub(crate) fn checkout_install(
        root: &Path,
        state: &Path,
        args: &[std::path::PathBuf],
    ) -> Result<ExitCode, Box<dyn Error>> {
        let mut child = Command::new("python3")
            .args(["-I", "-B", "-c", super::install_reader()])
            .arg(std::env::current_exe()?)
            .arg(root)
            .arg(state)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let result = {
            let mut reader = BufReader::new(
                child
                    .stdout
                    .take()
                    .ok_or("missing shard observation stream")?,
            );
            let mut writer = child.stdin.take().ok_or("missing shard command stream")?;
            authorize_install(&mut reader, &mut writer, state == Path::new("complete"))
        };
        let status = child.wait()?;
        if status.code() == Some(2) {
            return Ok(ExitCode::from(2));
        }
        let (result, receipt) = result?;
        if !status.success() {
            return Err("Actions shard installation did not finish".into());
        }
        if result["requested"] != 0 {
            println!("LEAN_ACTIONS_CACHE {receipt}");
        }
        println!("{result}");
        Ok(ExitCode::SUCCESS)
    }

    fn decimal(value: &str) -> bool {
        value
            .as_bytes()
            .first()
            .is_some_and(|b| matches!(b, b'1'..=b'9'))
            && value.bytes().all(|b| b.is_ascii_digit())
    }

    fn valid_owner(owner: &Owner) -> bool {
        let reference = owner.reference == "refs/heads/dev"
            || owner
                .reference
                .strip_prefix("refs/heads/integration-")
                .is_some_and(|suffix| {
                    !suffix.is_empty()
                        && suffix
                            .bytes()
                            .all(|b| b.is_ascii_alphanumeric() || b"._/-".contains(&b))
                });
        owner.commit.len() == 40
            && owner
                .commit
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
            && reference
            && decimal(&owner.run)
            && decimal(&owner.attempt)
    }

    fn valid_path(path: &str) -> bool {
        path.split('/')
            .all(|part| !part.is_empty() && part != "." && part != "..")
    }

    impl Index {
        fn module_inventory(&self) -> Option<BTreeSet<&str>> {
            let mut modules = BTreeSet::new();
            for (name, (canonical, group)) in &self.layout {
                if !seed_group(name == &sha(canonical), group.len()) {
                    return None;
                }
                for shard in group {
                    if !seed_shard(shard.len())
                        || !shard
                            .iter()
                            .all(|name| !name.is_empty() && modules.insert(name.as_str()))
                    {
                        return None;
                    }
                }
            }
            Some(modules)
        }

        fn snapshot_key(&self) -> Result<String, Box<dyn Error>> {
            let modules = self
                .module_inventory()
                .ok_or("invalid Actions shard layout or module")?;
            let entries = self.entries.iter().all(|(key, value)| {
                (self.layout.contains_key(key) || matches!(key.as_str(), "extras" | "report"))
                    && digest(value)
            });
            let fingerprints = self.entries.keys().eq(self.fingerprints.keys())
                && self.fingerprints.values().all(|value| digest(value));
            let sources = modules
                .into_iter()
                .eq(self.sources.keys().map(String::as_str))
                && self.sources.values().all(|value| digest(value));
            let coverage = self
                .required
                .keys()
                .any(|key| self.layout.contains_key(key))
                && self.required.iter().all(|(key, paths)| {
                    let mut seen = BTreeSet::new();
                    self.entries.contains_key(key)
                        && !paths.is_empty()
                        && paths.iter().all(|p| valid_path(p) && seen.insert(p))
                });
            if !complete_seed(
                self.state == "complete",
                valid_owner(&self.owner),
                entries,
                fingerprints,
                sources,
                coverage,
            ) {
                return Err("invalid complete Actions shard index".into());
            }
            let prefix = self.binding.addresses()?.snapshot_prefix;
            Ok(format!("{prefix}{}-{}", self.owner.run, self.owner.attempt))
        }
    }

    pub(crate) fn validate(path: &Path) -> Result<String, Box<dyn Error>> {
        // The legacy wire format specifies Python JSON encoding (including Unicode and numeric values).
        let decoded = Command::new("python3")
            .args(["-I", "-B", "-c", wire_reader()])
            .arg(path)
            .output()?;
        if !decoded.status.success() {
            return Err(String::from_utf8_lossy(&decoded.stderr).into_owned().into());
        }
        let index: Index = serde_json::from_slice(&decoded.stdout)?;
        index.snapshot_key()
    }
}
