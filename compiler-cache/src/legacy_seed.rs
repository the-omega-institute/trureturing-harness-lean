//! Identify a complete legacy Actions seed before consulting its publisher and cache inventory.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn wire_reader() -> &'static str {
    concat!(
        include_str!("python_json_wire.py"),
        "\n\n",
        include_str!("python_json_writers.py"),
        "\nwrite_seed_wire(sys.argv[1])\n"
    )
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn install_reader() -> &'static str {
    // The action forwards this observer's stderr, including the source of
    // the calling frame. Keep the released dispatcher separate from the
    // seed and report writers so their changes cannot shift that frame.
    concat!(
        include_str!("actions_install.py"),
        "\n",
        include_str!("python_json_wire.py"),
        r#"

# The private install verb precedes the binary, workspace and state.
if __name__ == "__main__":
    installer = install
    result = observe_plan(*sys.argv[2:5], sys.argv[5:], installer)

    # The controller reads the timing record only after the transaction.
    # Leave the final write outside the installer and its locks. Broken
    # pipes here must retain the released caller in the traceback.
    print(json.dumps(result, separators=(",", ":")))
"#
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

/// Empty selections bypass staging. Each other request uses at most four readers.
#[cfg_attr(verus_keep_ghost, verus_spec(readers => ensures
    readers == (if requested < 4 { requested } else { 4 }),
    (readers == 0) == (requested == 0),
))]
pub(crate) fn install_readers(requested: usize) -> usize {
    if requested < 4 { requested } else { 4 }
}

struct InstallOutcome {
    commit: bool,
    complete: bool,
    restored: usize,
    write_marker: bool,
}

/// Requests count keys. Available and missing count distinct digests independently.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.commit == (requested > 0 && (!required || missing == 0)),
    result.complete == (requested > 0 && complete && !scoped && missing == 0),
    result.restored == (if result.commit { available } else { 0 }),
    result.write_marker == (!complete && result.commit && available > 0),
))]
fn install_outcome(
    requested: usize,
    available: usize,
    missing: usize,
    required: bool,
    complete: bool,
    scoped: bool,
) -> InstallOutcome {
    let (commit, recovered) = installation(requested > 0, required, missing > 0, complete, scoped);
    let restored = if commit { available } else { 0 };
    InstallOutcome {
        commit,
        complete: recovered,
        restored,
        // Only a continuation can publish a marker, after the product writes succeed.
        write_marker: !complete && restored > 0,
    }
}

#[cfg(test)]
#[test]
fn installation_distinguishes_commit_from_complete_recovery() {
    for (requested, available, missing, complete, scoped, expected) in [
        (0, 0, 0, true, false, (false, false, 0)),
        (2, 0, 2, true, false, (true, false, 0)),
        (2, 1, 0, true, true, (true, false, 1)),
        (2, 1, 0, false, false, (true, false, 1)),
    ] {
        let result = install_outcome(requested, available, missing, false, complete, scoped);
        assert_eq!((result.commit, result.complete, result.restored), expected);
        assert_eq!(result.write_marker, !complete && expected.2 > 0);
    }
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
        address_membership, complete_seed, install_outcome, install_readers, restore_entry,
        seed_group, seed_shard, wire_reader,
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

    pub(super) type Fields<T> = BTreeMap<String, T>;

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

    #[derive(Deserialize, Serialize)]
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
            let child = crate::TEST_PROCESS.write().unwrap();
            let old = Command::new("python3")
                .args([
                    "-I",
                    "-B",
                    "-c",
                    concat!(
                        include_str!("python_json_wire.py"),
                        "\n\n",
                        include_str!("python_json_writers.py"),
                        "\njson.dump(encode_binding(json.loads(sys.argv[1])), sys.stdout)\n"
                    ),
                ])
                .arg(binding.to_string())
                .output()
                .unwrap();
            drop(child);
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

    // The installed reader rejected unpaired surrogate escapes while decoding
    // the full observation. Preserve serde's position in that original input.
    pub(crate) fn decode_owner_ref(
        fields: &serde_json::Map<String, Value>,
        commit: &str,
        reference: &str,
        run: &str,
        attempt: &str,
    ) -> Result<String, Box<dyn Error>> {
        let binding = Binding::from_checkout(fields.clone())?;
        let input = format!(
            r#"{{"binding":{},"owner":{{"commit":{},"ref":{},"run":{},"attempt":{}}}}}"#,
            wire_json(&serde_json::to_value(binding)?)?,
            wire_json(&json!(commit))?,
            reference,
            wire_json(&json!(run))?,
            wire_json(&json!(attempt))?,
        );
        #[derive(Deserialize)]
        struct Observation {
            owner: Owner,
        }
        Ok(serde_json::from_slice::<Observation>(input.as_bytes())?
            .owner
            .reference)
    }

    pub(crate) fn checkout_identity(root: &Path, state: &Path) -> Result<String, Box<dyn Error>> {
        #[derive(Serialize)]
        struct Identity {
            #[serde(flatten)]
            address: Addresses,
            owner: Owner,
        }
        let (binding, owner) = crate::actions_identity::runtime::observe(root, state)?;
        Ok(serde_json::to_string(&Identity {
            address: Binding::from_checkout(binding)?.addresses()?,
            owner: serde_json::from_value(owner)?,
        })?)
    }

    #[derive(Deserialize)]
    pub(super) struct PlanInputs {
        entries: Fields<String>,
        layout: Fields<Vec<Vec<String>>>,
        scope: Option<BTreeSet<String>>,
    }
    impl PlanInputs {
        pub(super) fn select(self) -> Fields<String> {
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
        use crate::actions_plan::runtime::{self, Arguments};
        let options = match runtime::parse(args) {
            Ok(Arguments::Plan(options)) => options,
            Ok(Arguments::Help) => return Err("expected value at line 1 column 1".into()),
            Err(reason) => {
                eprintln!("{}\n-c: error: {reason}", runtime::USAGE);
                return Ok(ExitCode::from(2));
            }
        };
        use crate::actions_index::runtime::Plan;
        let observed: PlanInputs = match options.observe(root, state) {
            Ok(Plan::Values(value)) => serde_json::from_value(value)?,
            Ok(Plan::Wire(wire)) => serde_json::from_slice(wire.as_bytes())?,
            Err(reason) => {
                eprintln!("{reason}");
                return Ok(ExitCode::FAILURE);
            }
        };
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
        let readers = install_readers(selected.len());
        // Both reply envelopes keep the observer's call sites intact. Python
        // includes the exact expressions in the action's forwarded errors.
        send(
            writer,
            &json!({"entries":{"payloads":selected, "readers":readers}}),
        )?;
        let staged = receive(reader)?;
        let verified: Fields<Option<String>> = serde_json::from_value(staged["verified"].clone())?;
        let decision = decide_install(&selected, &verified, required, complete, scoped)?;
        send(writer, &decision.reply())?;
        let timing = receive(reader)?;
        Ok(decision.finish(timing))
    }

    pub(super) struct PendingInstall<'a> {
        pub(super) outcome: super::InstallOutcome,
        requested: usize,
        missing: BTreeSet<&'a String>,
    }

    pub(super) fn decide_install<'a>(
        selected: &'a Fields<String>,
        verified: &Fields<Option<String>>,
        required: bool,
        complete: bool,
        scoped: bool,
    ) -> Result<PendingInstall<'a>, Box<dyn Error>> {
        if !verified.keys().eq(selected.keys()) {
            return Err("physical shard observations differ from the restore plan".into());
        }
        let mut available = BTreeSet::new();
        let mut missing = BTreeSet::new();
        for (key, digest) in selected {
            if verified[key].as_ref() == Some(digest) {
                available.insert(digest);
            } else {
                missing.insert(digest);
            }
        }
        let outcome = install_outcome(
            selected.len(),
            available.len(),
            missing.len(),
            required,
            complete,
            scoped,
        );
        Ok(PendingInstall {
            outcome,
            requested: selected.len(),
            missing,
        })
    }

    impl PendingInstall<'_> {
        fn reply(&self) -> Value {
            json!({"install":self.outcome.commit, "result":{"write_marker":self.outcome.write_marker}})
        }

        pub(super) fn finish(self, timing: Value) -> (Value, Value) {
            let Self {
                outcome,
                missing,
                requested,
            } = self;
            let result = json!({"available":outcome.restored, "missing":missing,
                            "requested":requested, "complete":outcome.complete});
            let receipt = json!({"layer":"shards", "status":"restore", "complete":outcome.complete,
                             "restored":outcome.restored, "missing":missing.len(), "requested":requested,
                             "extract_seconds":timing["extract_seconds"], "install_seconds":timing["install_seconds"]});
            (result, receipt)
        }
    }

    #[cfg(test)]
    mod install_tests {
        use super::*;

        #[test]
        fn install_observer_preserves_forwarded_error_frames() {
            let command = install_command(
                Path::new("cache"),
                Path::new("work tree"),
                Path::new("complete"),
                &["--index".into(), "missing.json".into()],
            );
            assert_eq!(command.get_program(), "python3");
            let args: Vec<_> = command.get_args().collect();
            assert_eq!(&args[..3], &["-I", "-B", "-c"]);
            assert_eq!(
                &args[4..],
                &[
                    "install",
                    "cache",
                    "work tree",
                    "complete",
                    "--index",
                    "missing.json"
                ]
            );
            // The action inherits stderr. These positions and excerpts from
            // the -c argument appear verbatim in the installed traceback.
            let lines: Vec<_> = args[3].to_str().unwrap().lines().collect();
            for (line, excerpt) in [
                (81, r#"raise ValueError("Actions shard index missing")"#),
                (
                    87,
                    r#"selected = exchange({"plan": observed, "require_complete": options.require_complete})["entries"]"#,
                ),
                (92, r#"summary = exchange({"verified": {}})["result"]"#),
                (
                    200,
                    "return installer(workspace, state, options, requested, plan_inputs)",
                ),
                (
                    214,
                    "result = observe_plan(*sys.argv[2:5], sys.argv[5:], installer)",
                ),
                (219, r#"print(json.dumps(result, separators=(",", ":")))"#),
            ] {
                assert_eq!(lines[line - 1].trim(), excerpt);
            }
            // Failure before selection closes the observer without a plan.
            let mut replies = Vec::new();
            let error = authorize_install(&mut &b""[..], &mut replies, true).unwrap_err();
            assert_eq!(error.to_string(), "cache observation stream closed");
            assert!(replies.is_empty());
        }

        #[test]
        fn receipt_counts_keys_and_distinct_digests_separately() {
            let entries = json!({"a":"x","b":"x","c":"y"});
            let partial = json!({"a":"x","b":null,"c":"wrong"});
            for (verified, required, install, restored, missing, complete) in [
                (&entries, true, true, 2, vec![], true),
                (&partial, false, true, 1, vec!["x", "y"], false),
                (&partial, true, false, 0, vec!["x", "y"], false),
            ] {
                let plan = json!({"plan":{"entries":entries,"layout":{},"scope":null},
                                  "require_complete":required});
                let staged = json!({"verified":verified});
                let timing = json!({"extract_seconds":0.125,"install_seconds":0.25});
                let input = format!("{plan}\n{staged}\n{timing}\n");
                let mut output = Vec::new();
                let (result, receipt) =
                    authorize_install(&mut input.as_bytes(), &mut output, true).unwrap();
                let expected = json!({"available":restored,"missing":missing,
                                      "requested":3,"complete":complete});
                assert_eq!(result, expected);
                let selection = json!({"entries":{"payloads":entries,"readers":3}});
                let decision = json!({"install":install,"result":{"write_marker":false}});
                assert_eq!(output, format!("{selection}\n{decision}\n").as_bytes());
                assert_eq!(
                    receipt,
                    json!({"layer":"shards","status":"restore","complete":complete,
                           "restored":restored,"missing":missing.len(),"requested":3,
                           "extract_seconds":0.125,"install_seconds":0.25})
                );
            }
        }

        #[test]
        fn observer_receives_bounded_readers_and_marker_only_for_committed_resume() {
            for (requested, complete, required, found, workers, marker) in [
                (0, false, false, 0, 0, false),
                (1, false, true, 1, 1, true),
                (2, false, false, 0, 2, false),
                (3, false, true, 2, 3, false),
                (4, false, false, 2, 4, true),
                (5, true, false, 5, 4, false),
                (6, false, true, 6, 4, true),
            ] {
                let entries: Fields<_> = (0..requested)
                    .map(|i| (i.to_string(), format!("digest{i}")))
                    .collect();
                let verified: Fields<_> = entries
                    .iter()
                    .enumerate()
                    .map(|(i, (key, digest))| (key.clone(), (i < found).then_some(digest)))
                    .collect();
                let plan = json!({"plan":{"entries":entries,"layout":{},"scope":null},
                                  "require_complete":required});
                let staged = json!({"verified":verified});
                let timing = json!({"extract_seconds":0,"install_seconds":0});
                let input = format!("{plan}\n{staged}\n{timing}\n");
                let mut output = Vec::new();
                let (result, _) =
                    authorize_install(&mut input.as_bytes(), &mut output, complete).unwrap();
                let mut replies = output.as_slice();
                assert_eq!(
                    receive(&mut replies).unwrap(),
                    json!({"entries":{"payloads":entries, "readers":workers}})
                );
                assert_eq!(
                    receive(&mut replies).unwrap()["result"]["write_marker"],
                    marker
                );
                assert!(replies.is_empty());
                assert_eq!(result["requested"], requested);
                assert!(result.get("write_marker").is_none());
            }
        }

        #[test]
        fn private_observations_feed_the_same_install_decision_and_timing_barrier()
        -> Result<(), Box<dyn Error>> {
            use crate::actions_stage::runtime::{Stage, observe_batch};
            use flate2::{Compression, write::GzEncoder};
            use std::fs;
            let root = std::env::temp_dir().join(format!("physical-{}", uuid::Uuid::new_v4()));
            let payload = root.join("build/lean-cache/shards/payload");
            fs::create_dir_all(&payload)?;
            let result = (|| -> Result<(), Box<dyn Error>> {
                let mut tar = tar::Builder::new(GzEncoder::new(Vec::new(), Compression::fast()));
                let mut header = tar::Header::new_ustar();
                header.set_mode(0o644);
                header.set_size(1);
                header.set_cksum();
                tar.append_data(&mut header, "lib/A", &b"a"[..])?;
                let bytes = tar.into_inner()?.finish()?;
                let digest = format!("{:x}", Sha256::digest(&bytes));
                fs::write(payload.join(format!("{digest}.tar.gz")), bytes)?;
                let missing = "f".repeat(64);
                let selected =
                    Fields::from([("group".into(), digest), ("extras".into(), missing.clone())]);
                let stage = Stage {
                    workspace: &root,
                    preparation: None,
                    unpacked: &root.join("private"),
                    registrations: &[".lake/build/lib".into()],
                    required: &json!({"group":["lib/A"]}),
                    quoted: false,
                    continuation: true,
                    semantics: crate::actions_stage::guard::Resolve::Python312,
                };
                let staged = observe_batch(&stage, &selected)?;
                let timing = json!({"extract_seconds":0.75,"install_seconds":0.5});
                for required in [false, true] {
                    let pending =
                        decide_install(&selected, &staged.verified, required, false, false)?;
                    assert_eq!(
                        pending.reply(),
                        json!({"install":!required,"result":{"write_marker":!required}})
                    );
                    let request = json!({"plan":{"entries":selected,"layout":{},"scope":null},"require_complete":required});
                    let response = json!({"verified":staged.verified});
                    let input = format!("{request}\n{response}\n{timing}\n");
                    let mut replies = Vec::new();
                    let observed = authorize_install(&mut input.as_bytes(), &mut replies, false)?;
                    assert_eq!(observed, pending.finish(timing.clone()));
                    assert_eq!(observed.0["missing"], json!([missing]));
                    assert_eq!(observed.1["install_seconds"], 0.5);
                    assert_eq!(observed.1["restored"], if required { 0 } else { 1 });
                }
                assert!(!root.join(".lake/build").exists());
                Ok(())
            })();
            fs::remove_dir_all(root)?;
            result
        }

        #[test]
        fn mismatched_keys_stop_before_install_and_missing_timing_prevents_receipt() {
            let request = json!({"plan":{"entries":{"a":"x"},"layout":{},"scope":null},
                                 "require_complete":false});
            for (key, diagnostic, replies) in [
                (
                    "b",
                    "physical shard observations differ from the restore plan",
                    1,
                ),
                ("a", "cache observation stream closed", 2),
            ] {
                let staged = json!({"verified":{(key):"x"}});
                let input = format!("{request}\n{staged}\n");
                let mut output = Vec::new();
                let error =
                    authorize_install(&mut input.as_bytes(), &mut output, false).unwrap_err();
                assert_eq!(error.to_string(), diagnostic);
                assert_eq!(output.iter().filter(|&&b| b == b'\n').count(), replies);
            }
        }
    }

    fn install_command(
        binary: &Path,
        root: &Path,
        state: &Path,
        args: &[std::path::PathBuf],
    ) -> Command {
        let mut command = Command::new("python3");
        command
            .args(["-I", "-B", "-c", super::install_reader(), "install"])
            .arg(binary)
            .arg(root)
            .arg(state)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped());
        command
    }

    pub(crate) fn checkout_install(
        root: &Path,
        state: &Path,
        args: &[std::path::PathBuf],
    ) -> Result<ExitCode, Box<dyn Error>> {
        let mut child = install_command(&std::env::current_exe()?, root, state, args).spawn()?;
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

// Keep this test module after the controller to preserve its diagnostic locations.
#[cfg(any(test, verus_keep_ghost))]
mod writer;
