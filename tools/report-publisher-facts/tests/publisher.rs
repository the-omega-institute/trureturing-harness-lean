//! Installed publisher protocol. The test executable doubles as Git and Lean.
#[path = "publisher/availability.rs"]
mod availability;
#[path = "publisher/catalog.rs"]
mod catalog;
#[path = "publisher/checkout.rs"]
mod checkout;
#[path = "publisher/deployment.rs"]
mod deployment;
#[path = "publisher/dispatch.rs"]
mod dispatch;
#[path = "publisher/final_operand.rs"]
mod final_operand;
#[path = "publisher/handoff.rs"]
mod handoff;
#[path = "publisher/inheritance.rs"]
mod inheritance;
#[path = "publisher/owner_layout.rs"]
mod owner_layout;
#[path = "publisher/poll.rs"]
mod poll;
#[path = "publisher/session.rs"]
mod session;
#[path = "publisher/units.rs"]
mod units;
#[path = "publisher/warm.rs"]
mod warm;
#[path = "publisher/worker_baseline.rs"]
mod worker_baseline;
#[path = "publisher/worker_parent.rs"]
mod worker_parent;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
fn packaging_inputs() {
    assert((0o755u32 & 0o111u32) != 0) by (bit_vector);
    assert((0o644u32 & 0o111u32) == 0) by (bit_vector);
    let yes = crate::package::complete(true, 0o755, 1, true, true);
    let missing = crate::package::complete(false, 0o755, 1, true, true);
    let data = crate::package::complete(true, 0o644, 1, true, true);
    let stale = crate::package::complete(true, 0o755, 1, false, true);
    let unlicensed = crate::package::complete(true, 0o755, 1, true, false);
    assert(yes && !missing && !data && !stale && !unlicensed);
}
}

#[cfg(not(verus_keep_ghost))]
fn main() {
    cases::run();
}

#[cfg(not(verus_keep_ghost))]
mod cases {
    use flate2::read::GzDecoder;
    use serde_json::{json, Value};
    use sha2::{Digest, Sha256};
    use std::env;
    use std::fs;
    use std::io::{self, BufRead, BufReader, Cursor, Write};
    use std::os::unix::fs::{symlink, PermissionsExt};
    use std::path::{Path, PathBuf};
    use std::process::{Child, Command, Output, Stdio};
    use zip::{write::SimpleFileOptions, ZipWriter};

    pub(super) const NAME: &str = "trureturing-compiled-judge-runtime";
    const READER: &str = "tools/scripts/worktree/ModuleArtifactHashes.lean";
    const BINARY: &str = env!("CARGO_BIN_EXE_trureturing-compiled-judge-runtime");
    const PACKAGE: &str = env!("CARGO_BIN_EXE_package-report-publisher");

    fn invalid_sibling(root: &Path) {
        let issuer = root.join("issuer");
        let binary = root.join(NAME);
        let output = root.join("retry.tar.gz");
        fs::copy(PACKAGE, &issuer).unwrap();
        let run = || {
            Command::new(&issuer)
                .env_clear()
                .arg(&output)
                .output()
                .unwrap()
        };
        let reject = || {
            assert!(!run().status.success());
            assert!(!output.exists());
        };
        reject();
        symlink(BINARY, &binary).unwrap();
        reject();
        fs::remove_file(&binary).unwrap();
        fs::write(&binary, []).unwrap();
        fs::set_permissions(&binary, fs::Permissions::from_mode(0o755)).unwrap();
        reject();
        fs::copy(BINARY, &binary).unwrap();
        fs::set_permissions(&binary, fs::Permissions::from_mode(0o644)).unwrap();
        reject();
        fs::set_permissions(&binary, fs::Permissions::from_mode(0o755)).unwrap();
        assert!(run().status.success());
        assert_eq!(
            fs::read(output).unwrap(),
            fs::read(root.join("publisher.tar.gz")).unwrap()
        );
    }

    fn package(root: &Path) -> PathBuf {
        let pack = |name: &str| {
            Command::new(PACKAGE)
                .env_clear()
                .arg(root.join(name))
                .output()
                .unwrap()
        };
        let archive = root.join("publisher.tar.gz");
        assert!(pack("publisher.tar.gz").status.success());
        let original = fs::read(&archive).unwrap();
        assert!(!pack("publisher.tar.gz").status.success());
        assert_eq!(fs::read(&archive).unwrap(), original);
        assert!(pack("again.tar.gz").status.success());
        assert_eq!(fs::read(root.join("again.tar.gz")).unwrap(), original);

        let install = root.join("publisher with spaces");
        fs::create_dir(&install).unwrap();
        let mut tar = tar::Archive::new(GzDecoder::new(&original[..]));
        let mut files = Vec::new();
        for entry in tar.entries().unwrap() {
            let mut entry = entry.unwrap();
            let path = entry.path().unwrap().into_owned();
            assert!(entry.header().entry_type().is_file());
            assert_eq!(
                entry.header().mode().unwrap(),
                if path == Path::new(NAME) {
                    0o755
                } else {
                    0o644
                }
            );
            files.push(path);
            assert!(entry.unpack_in(&install).unwrap());
        }
        assert_eq!(files, ["LICENSE", READER, NAME].map(PathBuf::from));
        assert_eq!(
            fs::read(install.join(READER)).unwrap(),
            include_bytes!("../../../compiler-cache/ModuleArtifactHashes.lean")
        );
        assert_eq!(
            fs::read(install.join("LICENSE")).unwrap(),
            include_bytes!("../../../tests/fixtures/LICENSE")
        );
        assert_eq!(
            fs::read(install.join(NAME)).unwrap(),
            fs::read(BINARY).unwrap()
        );
        install
    }

    pub(super) fn invoke(install: &Path, name: &str, input: &[u8]) -> Output {
        let child = Command::new(install.join(NAME))
            .env_clear()
            .env("PATH", "")
            .arg(name)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        finish(child, input)
    }

    fn finish(mut child: Child, input: &[u8]) -> Output {
        let sent = child.stdin.take().unwrap().write_all(input);
        let output = child.wait_with_output().unwrap();
        // Rejection can close stdin before the parent writes the request.
        if let Err(error) = sent {
            assert_eq!(error.kind(), io::ErrorKind::BrokenPipe);
            assert!(output.status.code().is_some_and(|code| code != 0));
        }
        output
    }

    pub(super) fn lines(install: &Path, name: &str, input: &[u8]) -> Vec<Value> {
        let out = invoke(install, name, input);
        assert!(
            out.status.success() && out.stderr.is_empty(),
            "{name}: {out:?}"
        );
        serde_json::Deserializer::from_slice(&out.stdout)
            .into_iter()
            .collect::<Result<_, _>>()
            .unwrap()
    }

    fn commands(install: &Path) {
        let help = invoke(install, "--help", b"");
        assert!(help.status.success() && help.stderr.is_empty());
        let words = String::from_utf8(help.stdout).unwrap();
        // The protected action checks the words independently for each phase.
        for name in [
            "report-publisher-bindings",
            "report-cache",
            "report-cache-batch",
            "report-read-catalog",
            "report-resolve-catalog",
            "report-restore-units",
            "report-restore-base",
            "report-final-operand",
            "report-final-lane",
            "report-save-units",
            "report-publish-catalog",
            "report-compiler-inventory",
            "report-compiler-availability",
            "report-inherited-compilers",
            "report-merge-catalog",
            "report-discover-units",
            "report-prepare-wave",
            "report-wave-evidence",
            "report-select-units",
            "report-observation-retry",
            "report-deployment",
            "report-unit-row",
            "report-unit-writes",
            "report-backfill-units",
            "report-lanes",
            "report-owner-lanes",
            "report-publication",
            "report-repair-missing",
            "report-repair-members",
            "report-fact-inputs",
            "report-archive-checks",
            "report-shard",
            "report-conflicts",
            "report-traces",
            "report-fingerprint",
            "report-early-groups",
            "report-source",
            "report-install",
            "report-row",
            "report-paired-shard",
            "report-hash-stream",
            "report-index",
            "report-owners",
            "report-projections",
            "report-dispatch",
            "report-workers",
            "report-assignment-name",
            "report-dispatch-batch",
            "report-checkout",
            "report-owner-layout",
            "report-ensure-owners",
            "report-cache-listing",
            "report-poll-workers",
            "report-coordinate",
            "report-compiler-session",
            "report-plan-job",
            "report-plan-source",
            "report-session",
            "report-writer",
            "report-plan-artifact",
            "report-worker-owner",
            "report-verify-worker",
            "report-inherit",
            "report-worker-baseline",
            "report-worker-parent",
            "report-wave",
            "report-ready-wave",
            "report-group-reads",
            "report-assigned-facts",
            "report-compose-facts",
            "report-phase",
            "report-frontiers",
            "report-address-page",
            "report-prebuilt-misses",
        ] {
            assert!(words.split_whitespace().any(|s| s == name), "{name}");
        }
        let work = tempfile::tempdir().unwrap();
        let request = work.path().join("empty.json");
        let output = work.path().join("out");
        fs::write(&request, "[]").unwrap();
        let cache = |op: &str| {
            invoke(
                install,
                "report-cache",
                json!([op, request, output]).to_string().as_bytes(),
            )
        };
        let inventory = invoke(install, "report-compiler-inventory", b"null\n");
        assert_eq!(inventory.status.code(), Some(1));
        assert!(inventory.stdout.is_empty());
        assert!(String::from_utf8_lossy(&inventory.stderr).contains("protected report publisher"));
        let denied = cache("put-unit");
        assert_eq!(denied.status.code(), Some(1));
        assert!(denied.stdout.is_empty() && !output.exists());
        assert!(String::from_utf8(denied.stderr)
            .unwrap()
            .contains("protected report publisher"));
        let compiler = invoke(
            install,
            "report-cache",
            json!([
                "compiler-unit",
                "a".repeat(64),
                "b".repeat(64),
                "10",
                output
            ])
            .to_string()
            .as_bytes(),
        );
        assert_eq!(compiler.status.code(), Some(2));
        assert!(compiler.stdout.is_empty() && !output.exists());
        assert!(String::from_utf8(compiler.stderr)
            .unwrap()
            .contains("protected report publisher"));
        let empty = cache("get-unit");
        assert!(empty.status.success() && empty.stderr.is_empty());
        assert_eq!(fs::read(output.join("hits.json")).unwrap(), b"{}");
        let batch = |operation: &str, entries: Value| {
            let mut request = json!({"operation":operation, "entries":entries, "directory":output});
            if operation == "mirror-unit" {
                request["source"] = json!("a".repeat(40));
            }
            invoke(
                install,
                "report-cache-batch",
                request.to_string().as_bytes(),
            )
        };
        fs::write(output.join("hits.json"), b"stale").unwrap();
        // A missing archive exposes reads before selection or workflow authorization.
        let fingerprint = "b".repeat(64);
        let unit = json!({"id":"c".repeat(64), "members":["A","B"], "fingerprint":fingerprint});
        let descriptor = json!({
            "members":["B","A","A"], "fingerprint":fingerprint, "sha256":"d".repeat(64), "bytes":10
        });
        let repeated = batch(
            "mirror-unit",
            json!({
                "units":[unit], "names":["A","A","B"], "path":output.join("missing.tar.gz"), "descriptor":descriptor
            }),
        );
        assert!(repeated.status.success());
        assert_eq!(repeated.stdout, b"[]\n");
        let mirror = |units: Value, archive: Value| {
            let result = batch(
                "mirror-unit",
                json!({
                    "units":units, "names":["B","A"], "path":output.join("missing.tar.gz"),
                    "descriptor":archive
                }),
            );
            assert_eq!(fs::read(output.join("hits.json")).unwrap(), b"stale");
            assert_eq!(fs::read_dir(&output).unwrap().count(), 1);
            result
        };
        let mut other = unit.clone();
        other["id"] = json!("e".repeat(64));
        other["fingerprint"] = json!("f".repeat(64));
        // The last exact row wins. A later partial row cannot shadow it.
        let mut partial = other.clone();
        partial["members"] = json!(["A"]);
        let denied = mirror(json!([other, unit, partial]), descriptor.clone());
        assert_eq!(denied.status.code(), Some(1));
        assert!(denied.stdout.is_empty());
        assert!(String::from_utf8_lossy(&denied.stderr).contains("protected report publisher"));

        let mut incomplete = descriptor.clone();
        incomplete["members"] = json!(["A"]);
        let mut reversed = unit.clone();
        reversed["members"] = json!(["B", "A"]);
        let mut with_facts = other.clone();
        with_facts["fingerprint"] = json!(fingerprint);
        with_facts["facts"] = json!({});
        let mut null_facts = with_facts.clone();
        null_facts["facts"] = Value::Null;
        for (units, archive) in [
            (json!([partial]), descriptor.clone()),
            (json!([reversed]), descriptor.clone()),
            (json!([unit]), incomplete),
            (json!([unit, other]), descriptor.clone()),
            (json!([unit, with_facts]), descriptor.clone()),
            (json!([unit, null_facts]), descriptor),
        ] {
            let skipped = mirror(units, archive);
            assert!(skipped.status.success(), "{skipped:?}");
            assert_eq!(skipped.stdout, b"[]\n");
        }
        for op in [
            "get-unit-assigned",
            "get-catalog-base",
            "put-unit",
            "put-catalog",
        ] {
            let denied = batch(op, json!({}));
            assert_eq!(denied.status.code(), Some(1));
            assert!(denied.stdout.is_empty());
            assert!(String::from_utf8_lossy(&denied.stderr).contains("protected report publisher"));
        }
        assert_eq!(fs::read(output.join("hits.json")).unwrap(), b"stale");
        let bad = batch("get-catalog-base", json!([]));
        assert_eq!(bad.status.code(), Some(1));
        assert!(bad.stdout.is_empty() && !output.join("hits.json").exists());
        let restored = batch("get-unit", json!([]));
        assert!(restored.status.success());
        assert_eq!(restored.stdout, b"{}\n");
        assert!(String::from_utf8_lossy(&restored.stderr)
            .contains(r#"Report cache verified bytes {"family":"unit","blobs":0,"bytes":0}"#));
        assert_eq!(fs::read(output.join("hits.json")).unwrap(), b"{}");
        assert_eq!(fs::read(output.join("requested.json")).unwrap(), b"[]\n");
        let catalog = |request: Value| {
            invoke(
                install,
                "report-read-catalog",
                request.to_string().as_bytes(),
            )
        };
        let rev = "a".repeat(40);
        let update = invoke(
            install,
            "report-publish-catalog",
            json!({
                "source":rev,"mathlib":rev,"units":[],"targets":{},"present":[],
                "facts":{},"planned":{},"upgrades":[],"state":{"catalog":null}
            })
            .to_string()
            .as_bytes(),
        );
        assert_eq!(update.status.code(), Some(1));
        assert!(update.stdout.is_empty());
        assert!(String::from_utf8_lossy(&update.stderr).contains("protected report publisher"));
        for request in [
            json!({"mathlib":rev,"source":"not-a-commit","wanted":[],"targets":{}}),
            json!({"mathlib":rev,"wanted":[],"targets":{},"endpoint":"unused"}),
        ] {
            let result = invoke(
                install,
                "report-resolve-catalog",
                request.to_string().as_bytes(),
            );
            assert_eq!(result.status.code(), Some(1));
            assert!(result.stdout.is_empty());
        }
        let empty_request = json!({"units":[],"wanted":[],"modules":{}});
        let two = format!("{empty_request}\n{empty_request}\n");
        assert_eq!(
            lines(install, "report-restore-units", two.as_bytes()),
            [json!([]), json!([])]
        );
        let key = "a".repeat(64);
        let assigned = json!({"units":[["slot",{"id":key,"members":["A"]}]],
            "wanted":["A"],"modules":{},"addresses":{(key.clone()):"assigned"}});
        let deny = invoke(
            install,
            "report-restore-units",
            assigned.to_string().as_bytes(),
        );
        assert_eq!(deny.status.code(), Some(1));
        assert!(deny.stdout.is_empty());
        assert!(String::from_utf8_lossy(&deny.stderr).contains("protected report publisher"));
        let save = invoke(
            install,
            "report-save-units",
            json!({"source":rev,"units":[],"modules":{},"available":[],"prepared_facts":[]})
                .to_string()
                .as_bytes(),
        );
        assert_eq!(save.status.code(), Some(1));
        assert!(save.stdout.is_empty());
        assert!(String::from_utf8_lossy(&save.stderr).contains("protected report publisher"));
        let empty = catalog(json!({"mode":"history","mathlib":rev,"sources":[]}));
        assert!(empty.status.success() && empty.stdout.is_empty());
        for request in [
            json!({"mode":"read","mathlib":rev,"for_publication":true}),
            json!({"mode":"history","mathlib":rev,"sources":["broken"]}),
            json!({"mode":"history","mathlib":rev,"sources":[],"endpoint":""}),
            json!({"mode":"recovery","mathlib":rev,"source":rev,"remaining_ms":1000}),
        ] {
            let result = catalog(request);
            assert_eq!(result.status.code(), Some(1));
            assert!(result.stdout.is_empty());
        }
        publisher_bindings(install, &words);
        observation_retry(install);
        let version = invoke(install, "--version", b"");
        assert!(version.status.success() && version.stderr.is_empty());
        assert_eq!(
            version.stdout,
            format!("{NAME} {}\n", env!("CARGO_PKG_VERSION")).as_bytes()
        );
        for args in [
            vec![],
            vec!["--help", "extra"],
            vec!["report-archive-checks", "extra"],
            vec!["report-prepare-wave", "extra"],
            vec!["report-compiler-availability", "extra"],
            vec!["report-inherited-compilers", "extra"],
            vec!["report-assignment-name", "extra"],
            vec!["report-verify-worker", "extra"],
            vec!["report-inherit", "extra"],
            vec!["report-worker-baseline", "extra"],
            vec!["report-final-operand", "extra"],
            vec!["report-coordinate", "extra"],
            vec!["report-worker-parent", "extra"],
        ] {
            let bad = Command::new(install.join(NAME))
                .env_clear()
                .args(args)
                .output()
                .unwrap();
            assert_eq!(bad.status.code(), Some(2));
            assert!(bad.stdout.is_empty());
        }
        for flag in [
            "report-phase",
            "report-archive-checks ",
            "--host-root",
            "report-worker",
        ] {
            let bad = invoke(install, flag, b"");
            assert_eq!(bad.status.code(), Some(2));
            assert!(bad.stdout.is_empty());
        }
        assert_eq!(
            lines(
                install,
                "report-fact-inputs",
                br#"[null,{"A":[]},{"A":[]},{}]"#
            ),
            [json!([{},{"A":[]}])]
        );
        assert_eq!(
            lines(install, "report-assigned-facts", b"[null,{},{},{}]"),
            [json!([{}, {}])]
        );
        assert_eq!(
            lines(install, "report-frontiers", b"[[],[],{}]\n"),
            [json!({"visited":[],"covered":[]})]
        );
        assert_eq!(
            lines(install, "report-compose-facts", b"[[],{},[],false,false]\n"),
            [json!({"ready":[]})]
        );
        assert_eq!(
            lines(
                install,
                "report-archive-checks",
                br#"["report-address-page",[true,null,[]]]"#
            ),
            [json!(["replace", []])]
        );
        let key = "a".repeat(64);
        let mut group = json!({"members":{"A":key}});
        let deep = (0..130).fold(Value::Null, |value, _| Value::Array(vec![value]));
        group["asset"] = deep;
        let request = json!(["report-owners",["commit","v1",{"A":group},{"A":key}]]);
        let mut invalid = request.clone();
        invalid[1][2]["A"]["members"]["A"] = json!("bad");
        let mut missing = request.clone();
        missing[1][2]["A"]
            .as_object_mut()
            .unwrap()
            .remove("members");
        let mut array = request.clone();
        array[1][2]["B"] = json!([{"B": key}]);
        array[1][3] = json!({"B": key});
        let mut refresh = request.clone();
        refresh[1][2]["A"]["asset"] = Value::Null;
        let stream = format!("{request}\n{invalid}\n{missing}\n{array}\n{refresh}\n");
        let selected = json!([{"A":key},["A"],["commit-A-report","commit-A.tar.gz-report","v1-A.tar.gz-report"]]);
        assert_eq!(
            lines(install, "report-archive-checks", stream.as_bytes()),
            [
                selected.clone(),
                Value::Null,
                Value::Null,
                Value::Null,
                selected
            ]
        );
        let mut unrelated = request;
        unrelated[0] = json!("report-source");
        let bad = invoke(
            install,
            "report-archive-checks",
            unrelated.to_string().as_bytes(),
        );
        assert_eq!(bad.status.code(), Some(1));
        assert!(bad.stdout.is_empty());
        for op in ["candidates", "report-mirrors"] {
            let malformed = json!([op, [["missing fields"]]]);
            let bad = invoke(
                install,
                "report-archive-checks",
                malformed.to_string().as_bytes(),
            );
            assert_eq!(bad.status.code(), Some(1));
            assert!(bad.stdout.is_empty());
            assert!(!bad.stderr.is_empty());
        }
        let failed = invoke(
            install,
            "report-archive-checks",
            b"[\"report-source\",null]\n[\"unknown\",null]\n",
        );
        assert_eq!(failed.status.code(), Some(1));
        assert_eq!(failed.stdout, b"false\n");
        assert_eq!(
            failed.stderr,
            b"report-archive-checks: unknown report archive operation\n"
        );
    }

    fn publisher_bindings(install: &Path, help: &str) {
        const COMMAND: &str = "report-publisher-bindings";
        const SAVE: &str = "report-save-units";
        let check = |op: &str, commands: &[&str], published: bool, expected: Value| {
            let request = json!([op, commands, published]);
            assert_eq!(
                lines(install, COMMAND, request.to_string().as_bytes()),
                [expected],
                "{request}"
            );
        };
        let reply = |(set, clear): (&str, &str), compiler: bool, scribe: bool| {
            json!({
                "set": set.split_whitespace().collect::<Vec<_>>(),
                "clear": clear.split_whitespace().collect::<Vec<_>>(),
                "compiler": compiler, "scribe": scribe
            })
        };
        let installed: Vec<_> = help.split_whitespace().collect();
        let mut historical = installed.clone();
        historical.retain(|&word| word != SAVE);
        let mut lookalikes = historical.clone();
        lookalikes.extend([
            "pre-report-save-units",
            "report-save-units-old",
            "REPORT-SAVE-UNITS",
        ]);
        let facts = "report-publication report-fact-inputs report-archive-checks report-shard \
                     report-conflicts report-traces report-fingerprint report-source report-install \
                     report-row report-hash-stream report-index report-owners report-projections";
        let reuse = (
            "UNIT_ROW UNIT_WRITES PUBLICATION FACT_INPUTS ARCHIVE SHARD CONFLICTS TRACE FINGERPRINT \
             SOURCE INSTALL ROW HASH_STREAM INDEX OWNERS PROJECTIONS WORKER_OWNER ASSIGNED_FACTS COMPOSER",
            "BACKFILL_UNITS LANES OWNER_LANES REPAIR PAIRED_SHARD DISPATCH PHASE PLAN SESSION WAVE READY_WAVE",
        );
        let without_repair = (
            "UNIT_ROW PUBLICATION",
            "UNIT_WRITES BACKFILL_UNITS LANES OWNER_LANES REPAIR FACT_INPUTS ARCHIVE SHARD CONFLICTS \
             TRACE FINGERPRINT SOURCE INSTALL ROW PAIRED_SHARD HASH_STREAM INDEX OWNERS PROJECTIONS \
             DISPATCH PHASE PLAN SESSION WORKER_OWNER WAVE READY_WAVE ASSIGNED_FACTS COMPOSER",
        );
        // Required words are in diagnostic order. The two reader snapshots are
        // independent expectations for minimal and fully capable installations.
        // Compiler pins are (historical, with SAVE), each for published [false, true].
        let cases = [
            (
                "coordinate",
                format!("report-unit-row report-lanes report-owner-layout report-checkout report-compiler-availability report-inherited-compilers report-owner-lanes report-ensure-owners report-cache-listing {facts} report-dispatch \
                         report-workers report-assignment-name report-dispatch-batch report-poll-workers report-coordinate report-compiler-session \
                         report-phase report-plan-job report-plan-source report-session report-writer report-plan-artifact \
                         report-prepare-wave report-wave-evidence report-merge-catalog report-select-units"),
                "report-paired-shard",
                ([true, true], [true, true]),
                false,
                (
                    "UNIT_ROW LANES OWNER_LANES PUBLICATION FACT_INPUTS ARCHIVE SHARD CONFLICTS TRACE \
                     FINGERPRINT SOURCE INSTALL ROW HASH_STREAM INDEX OWNERS PROJECTIONS DISPATCH PHASE \
                     PLAN SESSION READY_WAVE",
                    "UNIT_WRITES BACKFILL_UNITS REPAIR PAIRED_SHARD WORKER_OWNER WAVE ASSIGNED_FACTS COMPOSER",
                ),
                (
                    "UNIT_ROW LANES OWNER_LANES PUBLICATION FACT_INPUTS ARCHIVE SHARD CONFLICTS TRACE \
                     FINGERPRINT SOURCE INSTALL ROW PAIRED_SHARD HASH_STREAM INDEX OWNERS PROJECTIONS \
                     DISPATCH PHASE PLAN SESSION READY_WAVE",
                    "UNIT_WRITES BACKFILL_UNITS REPAIR WORKER_OWNER WAVE ASSIGNED_FACTS COMPOSER",
                ),
            ),
            (
                "publish",
                format!("report-unit-row report-unit-writes report-lanes report-owner-layout report-checkout report-compiler-availability report-inherited-compilers {facts} report-worker-owner \
                         report-verify-worker report-inherit report-worker-baseline report-worker-parent report-wave report-compose-facts report-select-units report-prebuilt-misses"),
                "report-paired-shard",
                ([false, false], [true, true]),
                false,
                (
                    "UNIT_ROW UNIT_WRITES LANES PUBLICATION FACT_INPUTS ARCHIVE SHARD CONFLICTS TRACE \
                     FINGERPRINT SOURCE INSTALL ROW HASH_STREAM INDEX OWNERS PROJECTIONS WORKER_OWNER WAVE COMPOSER",
                    "BACKFILL_UNITS OWNER_LANES REPAIR PAIRED_SHARD DISPATCH PHASE PLAN SESSION READY_WAVE ASSIGNED_FACTS",
                ),
                (
                    "UNIT_ROW UNIT_WRITES LANES PUBLICATION FACT_INPUTS ARCHIVE SHARD CONFLICTS TRACE \
                     FINGERPRINT SOURCE INSTALL ROW PAIRED_SHARD HASH_STREAM INDEX OWNERS PROJECTIONS \
                     WORKER_OWNER WAVE COMPOSER",
                    "BACKFILL_UNITS OWNER_LANES REPAIR DISPATCH PHASE PLAN SESSION READY_WAVE ASSIGNED_FACTS",
                ),
            ),
            (
                "reuse",
                format!("report-unit-row report-unit-writes {facts} report-worker-owner \
                         report-verify-worker report-inherit report-worker-baseline report-worker-parent report-assigned-facts report-compose-facts report-reuse"),
                "",
                ([false, false], [true, true]),
                false,
                reuse,
                reuse,
            ),
            (
                "backfill",
                format!("report-unit-row report-backfill-units report-lanes report-owner-layout report-checkout report-compiler-availability report-inherited-compilers report-owner-lanes report-ensure-owners report-cache-listing {facts} \
                         report-compose-facts report-merge-catalog report-select-units"),
                "report-paired-shard",
                ([true, false], [true, true]),
                true,
                (
                    "UNIT_ROW BACKFILL_UNITS LANES OWNER_LANES PUBLICATION FACT_INPUTS ARCHIVE SHARD \
                     CONFLICTS TRACE FINGERPRINT SOURCE INSTALL ROW HASH_STREAM INDEX OWNERS PROJECTIONS COMPOSER",
                    "UNIT_WRITES REPAIR PAIRED_SHARD DISPATCH PHASE PLAN SESSION WORKER_OWNER WAVE READY_WAVE ASSIGNED_FACTS",
                ),
                (
                    "UNIT_ROW BACKFILL_UNITS LANES OWNER_LANES PUBLICATION FACT_INPUTS ARCHIVE SHARD \
                     CONFLICTS TRACE FINGERPRINT SOURCE INSTALL ROW PAIRED_SHARD HASH_STREAM INDEX OWNERS \
                     PROJECTIONS COMPOSER",
                    "UNIT_WRITES REPAIR DISPATCH PHASE PLAN SESSION WORKER_OWNER WAVE READY_WAVE ASSIGNED_FACTS",
                ),
            ),
            (
                "finalize-lane",
                "report-unit-row report-publication report-discover-units".to_owned(),
                "report-repair-missing report-repair-members",
                ([false, false], [false, false]),
                false,
                without_repair,
                (
                    "UNIT_ROW PUBLICATION REPAIR",
                    "UNIT_WRITES BACKFILL_UNITS LANES OWNER_LANES FACT_INPUTS ARCHIVE SHARD CONFLICTS \
                     TRACE FINGERPRINT SOURCE INSTALL ROW PAIRED_SHARD HASH_STREAM INDEX OWNERS PROJECTIONS \
                     DISPATCH PHASE PLAN SESSION WORKER_OWNER WAVE READY_WAVE ASSIGNED_FACTS COMPOSER",
                ),
            ),
        ];
        for (op, required, optional, (legacy, current), scribe, minimal, full) in cases {
            let required: Vec<_> = required.split_whitespace().collect();
            let mut repeated = required.clone();
            repeated.extend([SAVE, SAVE]);
            for (i, published) in [false, true].into_iter().enumerate() {
                check(op, &installed, published, reply(full, current[i], scribe));
                check(op, &historical, published, reply(full, legacy[i], scribe));
                check(op, &lookalikes, published, reply(full, legacy[i], scribe));
                check(op, &required, published, reply(minimal, legacy[i], scribe));
                check(op, &repeated, published, reply(minimal, current[i], scribe));
                check(
                    op,
                    &[SAVE, "report-unit-row", SAVE],
                    published,
                    json!({"missing": required[1]}),
                );
            }
            let mut selected = required.clone();
            selected.extend(["report-unit-row", "report-paired-shard-old"]);
            check(op, &selected, true, reply(minimal, legacy[1], scribe));
            selected.extend(optional.split_whitespace());
            selected.reverse();
            check(op, &selected, false, reply(full, legacy[0], scribe));

            for (i, &missing) in required.iter().enumerate() {
                let lookalike = format!("{missing}-old");
                let mut single = installed.clone();
                single.retain(|&word| word != missing);
                single.push(&lookalike);
                check(op, &single, false, json!({"missing": missing}));
                // Omit the entire suffix to distinguish the first failure from later ones.
                check(op, &required[..i], true, json!({"missing": missing}));
            }
        }
        for partial in [
            ["report-repair-missing", "report-repair-members-old"],
            ["report-repair-members", "report-repair-missing-old"],
        ] {
            check(
                "finalize-lane",
                &[
                    "report-unit-row",
                    "report-publication",
                    "report-discover-units",
                    partial[0],
                    partial[1],
                ],
                false,
                reply(without_repair, false, false),
            );
        }
        for input in [
            "",
            "null",
            r#"{"operation":"publish","commands":[],"published":false}"#,
            r#"["restore",[],false]"#,
            r#"["publish-old",[],false]"#,
            r#"[null,[],false]"#,
            r#"["publish",null,false]"#,
            r#"["coordinate","report-unit-row",false]"#,
            r#"["reuse",["report-unit-row",1],true]"#,
            r#"["backfill",[],"true"]"#,
            r#"["publish",[],0]"#,
            r#"["coordinate",[]]"#,
            r#"["coordinate",[],false,null]"#,
            r#"["finalize-lane",[],false"#,
            r#"["backfill",[],false]garbage"#,
            r#"["publish",[],false] {}"#,
            "[\"finalize-lane\",[\"report-unit-row\",\"report-publication\",\"report-discover-units\"],false]\n[\"reuse\",[],true]\n",
        ] {
            let bad = invoke(install, COMMAND, input.as_bytes());
            assert_eq!(bad.status.code(), Some(1), "{input}: {bad:?}");
            assert!(bad.stdout.is_empty(), "{input}: {bad:?}");
        }
        assert_eq!(
            lines(
                install,
                COMMAND,
                b"[\"finalize-lane\",[\"report-unit-row\",\"report-publication\",\"report-discover-units\"],false]\n"
            ),
            [reply(without_repair, false, false)]
        );
    }

    fn observation_retry(install: &Path) {
        const COMMAND: &str = "report-observation-retry";
        let check = |input: &str, expected: Value| {
            assert_eq!(
                lines(install, COMMAND, input.as_bytes()),
                [expected],
                "{input}"
            );
        };

        // Read diagnostics join both fields. Quota takes priority even at the retry limit.
        for input in [
            r#"["read","HTTP 500","upstream hTtP 4290",0]"#,
            r#"["read","gh: API rate limit exceeded for installation. (HTTP 403)","",5]"#,
            r#"["read","SECONDARY","Rate Limit",1]"#,
            r#"["reconcile",""," \t(HTTp 429)\r\n",0]"#,
            r#"["reconcile","","gh: RATE LIMIT reached (http 403)  ",5]"#,
        ] {
            check(input, json!("quota"));
        }
        for (input, seconds) in [
            (r#"["read","HTTP","408!",0]"#, 5),
            (r#"["read","(http 500)","",1]"#, 10),
            (r#"["read","","gh: Server Error (HTTP 502)",2]"#, 20),
            (r#"["read","xHTTP 503 HTTP 5030","-HtTp 503:",3]"#, 40),
            // A combining accent is not a word character in the host pattern.
            (r#"["read","HTTP 504\u0301","",4]"#, 80),
            (r#"["read","","HTTP 618:",0]"#, 5),
            (r#"["read","GitHub connection interrupted","",2]"#, 20),
        ] {
            check(input, json!(["transient", seconds]));
        }
        for input in [
            r#"["read","permission denied (HTTP 403)","HTTP 501",0]"#,
            r#"["read","_HTTP 408 HTTP 500_ \u00e9HTTP 502","HTTP 503\u00e9 HTTP 5040 HTTP 618x",0]"#,
            r#"["read","HTTP  502","HTTP\t500",1]"#,
            r#"["read","GitHub connection interrupted","HTTP 618:",5]"#,
            r#"["reconcile","API rate limit exceeded (HTTP 429)","",0]"#,
            r#"["reconcile","rate limit","gh: Resource not accessible (HTTP 403)",0]"#,
            r#"["reconcile","","gh: upstream API rate limit exceeded (HTTP 502)",0]"#,
            r#"["reconcile","","GitHub connection interrupted (HTTP 618)",0]"#,
            r#"["reconcile","","gh: HTTP 429",0]"#,
            r#"["reconcile","","(HTTP 429) trailing text",0]"#,
        ] {
            check(input, json!("propagate"));
        }

        // A server reset changes this wait independently of the next fallback delay.
        for (input, expected) in [
            (r#"["quota",60,0,800,100]"#, [701_u64, 120]),
            (r#"["quota",120,null,800,100]"#, [120, 240]),
            (r#"["quota",240,1,800,100]"#, [240, 480]),
            (r#"["quota",480,0,null,100]"#, [480, 900]),
            (r#"["quota",900,0,150,100]"#, [51, 900]),
            (r#"["quota",60,-9223372036854775808,800,100]"#, [60, 120]),
            (r#"["quota",60,0,0,0]"#, [1, 120]),
            (r#"["quota",120,0,-9223372036854775808,100]"#, [1, 240]),
            (r#"["quota",240,0,800,18446744073709551615]"#, [1, 480]),
            (
                r#"["quota",900,0,9223372036854775807,0]"#,
                [9223372036854775808, 900],
            ),
        ] {
            check(input, json!(expected));
        }

        for (case, input) in [
            "",
            r#"["private-mode","private-error","private-stderr",0]"#,
            r#"["read",null,"private-stderr",0]"#,
            r#"["reconcile","private-error",false,0]"#,
            r#"["read","private-error","private-stderr",-1]"#,
            r#"["reconcile","private-error","private-stderr",6]"#,
            r#"["read","private-error","private-stderr",1.0]"#,
            r#"["read","private-error","private-stderr",0"#,
            r#"["read","private-error","private-stderr"]"#,
            r#"["read","private-error","private-stderr",0,"private-extra"]"#,
            r#"["quota",61,null,null,123456789]"#,
            r#"["quota",60,false,null,123456789]"#,
            r#"["quota",60,9223372036854775808,null,123456789]"#,
            r#"["quota",60,0,-9223372036854775809,123456789]"#,
            r#"["quota",60,0,"private-reset",123456789]"#,
            r#"["quota",60,0,123456789,-1]"#,
            r#"["quota",60,null,null,18446744073709551616]"#,
            r#"["quota",60,null,null,0,"private-extra"]"#,
            r#"["read","private-error","private-stderr",0]
               ["quota",60,null,null,0]"#,
        ]
        .iter()
        .enumerate()
        {
            let bad = invoke(install, COMMAND, input.as_bytes());
            assert_eq!(bad.status.code(), Some(1), "invalid request {case}");
            assert!(bad.stdout.is_empty(), "partial response to request {case}");
            let stderr = String::from_utf8_lossy(&bad.stderr).to_lowercase();
            for marker in [
                "private-",
                "123456789",
                "922337203685477",
                "184467440737095",
            ] {
                assert!(!stderr.contains(marker), "input leaked for request {case}");
            }
        }
        check("[\"quota\",60,null,null,100]\n", json!([60, 120]));
    }

    fn inherited_facts(install: &Path) {
        let own = "c".repeat(64);
        let key = |name, parents: Value| {
            format!(
                "{:x}",
                Sha256::digest(
                    json!(["lean-report-root-facts-v1", null, name, own, parents]).to_string()
                )
            )
        };
        let a = key("A", json!([]));
        let b = key("B", json!([["A", a]]));
        let input =
            json!([null,{"A":[],"Bridge":["A"],"B":["Bridge"]},{"A":[],"B":[]},{"A":own,"B":own}]);
        let output = lines(install, "report-fact-inputs", input.to_string().as_bytes());
        assert_eq!(output, [json!([{"A":a,"B":b},{"A":[],"B":["A"]}])]);
        let mut assignment = json!([null,{"B":b},{"B":own},{"B":{"A":a}}]);
        assert_eq!(
            lines(
                install,
                "report-assigned-facts",
                assignment.to_string().as_bytes()
            ),
            [json!([{"A":a,"B":b},{"B":["A"]}])]
        );
        assignment[3]["B"]["A"] = json!(own);
        let failed = invoke(
            install,
            "report-assigned-facts",
            assignment.to_string().as_bytes(),
        );
        assert_eq!(failed.status.code(), Some(1));
        assert!(failed.stdout.is_empty());
        assert_eq!(
            failed.stderr,
            b"report-assigned-facts: report fact differs from its protected input\n"
        );
    }

    fn prepare_wave_request() -> Value {
        json!({
            "workers": 2, "shards_per_batch": 4, "targets": {}, "available": [], "exclude": [],
            "modules": {}, "units": [], "cached": {}, "paired": {}, "published": [],
            "previous": [], "legacy": [], "facts": {}, "fact_parents": {}
        })
    }

    const WAVE_MATHLIB: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

    fn wave_fixture_digest(value: &str) -> String {
        format!("{:x}", Sha256::digest(value.as_bytes()))
    }

    fn prepare_wave_units(
        install: &Path,
        receipts: &[(&str, Vec<String>)],
        facts: &Value,
    ) -> Value {
        let rows: Vec<_> = receipts
            .iter()
            .map(|(key, members)| {
                let plan: Vec<_> = members
                    .iter()
                    .map(|name| {
                        json!([name, true, wave_fixture_digest(name), facts[name.as_str()]])
                    })
                    .collect();
                json!([key, plan, {"sha256": wave_fixture_digest(key), "bytes": 87}])
            })
            .collect();
        let request = json!([true, WAVE_MATHLIB, rows]);
        let [units]: [Value; 1] = lines(
            install,
            "report-select-units",
            request.to_string().as_bytes(),
        )
        .try_into()
        .unwrap();
        units
    }

    fn prepare_wave_shard(install: &Path, group: &str, names: &[String]) -> Value {
        let members: Vec<_> = names
            .iter()
            .map(|name| (name, wave_fixture_digest(name)))
            .collect();
        let request = json!([
            "report-row",
            [WAVE_MATHLIB, format!("v4.31.0-{group}.tar.gz"), members]
        ]);
        let [row]: [Value; 1] = lines(
            install,
            "report-archive-checks",
            request.to_string().as_bytes(),
        )
        .try_into()
        .unwrap();
        row
    }

    fn prepare_wave_published_reads(install: &Path, check: &impl Fn(&Value, Value)) {
        let mut request = prepare_wave_request();
        let keys = ["a", "b", "c", "d"].map(|key| key.repeat(64));
        let [a, b, c, d] = keys.each_ref().map(String::as_str);
        let receipts = [a, b, c, d].map(|key| {
            let prefix = &key[..1];
            (
                key,
                (0..32)
                    .map(|i| format!("{prefix}.M{i:02}"))
                    .collect::<Vec<_>>(),
            )
        });
        let mut available = Vec::new();
        for (_, members) in &receipts {
            for name in members {
                request["targets"][name.as_str()] = json!({"deps": [], "report_inputs": [name]});
                request["modules"][name.as_str()] = json!([
                    format!("{}.lean", name.replace('.', "/")),
                    ".lake/build",
                    null
                ]);
                available.push(name.as_str());
            }
        }
        // The compiler receipts for all paired members have been confirmed.
        request["available"] = json!(available);
        request["published"] = json!(["left", "right"]);
        request["units"] = prepare_wave_units(install, &receipts, &json!({}));
        let units = Value::Object(
            request["units"]
                .as_array()
                .unwrap()
                .iter()
                .map(|pair| (pair[0].as_str().unwrap().to_owned(), pair[1].clone()))
                .collect(),
        );
        let members = |[first, second]: [&str; 2]| {
            let mut names: Vec<_> = [first, second]
                .into_iter()
                .flat_map(|key| units[key]["members"].as_array().unwrap())
                .map(|name| name.as_str().unwrap().to_owned())
                .collect();
            names.sort_unstable();
            names
        };
        let lane = |keys: [&str; 2], shard: &str| {
            let [first, second] = keys;
            json!({
                "modules": members(keys), "owners": [], "units": keys,
                "unit_ids": {(first): units[first]["id"], (second): units[second]["id"]},
                "read_units": [], "addresses": {}, "source_shards": [shard],
                "previous": [], "legacy": []
            })
        };
        // The initial lanes are [a, b] and [c, d]. The crossing cases save
        // two downloads. Swapping the last case's lanes would save none.
        for (left, right, expected_lanes) in [
            ([a, c], [b, d], [([a, c], "left"), ([b, d], "right")]),
            ([b, c], [a, d], [([b, c], "left"), ([a, d], "right")]),
            ([c, d], [a, b], [([a, b], "right"), ([c, d], "left")]),
        ] {
            request["paired"] = json!({
                "left": prepare_wave_shard(install, "left", &members(left)),
                "right": prepare_wave_shard(install, "right", &members(right))
            });
            check(
                &request,
                json!({
                    "lanes": expected_lanes.map(|(keys, shard)| lane(keys, shard)),
                    "reuse": {
                        "modules": request["modules"], "shards": request["paired"],
                        "cached": {}, "units": units
                    },
                    "observation": [4, 0, 0, 2]
                }),
            );
        }
    }

    fn prepare_wave_mixed_evidence(
        install: &Path,
        check: &impl Fn(&Value, Value),
        reject: &impl Fn(&str, &Value),
    ) {
        let targets = json!({
            "D5.Blocked": {"deps": ["D5.Bridge"], "report_inputs": ["D5.Blocked"]},
            "D5.Bridge": {"deps": ["D5.Root"]},
            "D5.Busy": {"deps": [], "report_inputs": ["D5.Busy"]},
            "D5.Cached": {"deps": [], "report_inputs": ["D5.Cached"]},
            "D5.CachedSibling": {"deps": [], "report_inputs": ["D5.CachedSibling"]},
            "D5.Fresh": {"deps": [], "report_inputs": ["D5.Fresh", "Reg.Claim"]},
            "D5.Legacy": {"deps": ["D5.Bridge"], "report_inputs": ["D5.Legacy"]},
            "D5.Physical": {"deps": [], "report_inputs": ["D5.Physical"]},
            "D5.Previous": {"deps": ["D5.Bridge"], "report_inputs": ["D5.Previous"]},
            "D5.Root": {"deps": [], "report_inputs": ["D5.Root"]},
            "Reg.Claim": {"deps": []}
        });
        let target_rows = targets.as_object().unwrap();
        let graph: serde_json::Map<_, _> = target_rows
            .iter()
            .map(|(name, row)| (name.clone(), row["deps"].clone()))
            .collect();
        let reports: serde_json::Map<_, _> = target_rows
            .iter()
            .filter_map(|(name, row)| Some((name.clone(), row.get("report_inputs")?.clone())))
            .collect();
        let report_keys: serde_json::Map<_, _> = reports
            .keys()
            .map(|name| (name.clone(), json!(wave_fixture_digest(name))))
            .collect();
        let fact_request = json!([null, graph, reports, report_keys]);
        let [fact_reply]: [Value; 1] = lines(
            install,
            "report-fact-inputs",
            fact_request.to_string().as_bytes(),
        )
        .try_into()
        .unwrap();
        let [facts, fact_parents] = fact_reply.as_array().unwrap().as_slice() else {
            panic!("invalid fact graph reply: {fact_reply}");
        };
        let root_fact = &facts["D5.Root"];

        let keys = ["e", "c", "d", "b"].map(|digit| digit.repeat(64));
        let [hot_key, cold_key, busy_key, blocked_key] = keys.each_ref().map(String::as_str);
        let receipts = [
            (
                hot_key,
                ["D5.CachedSibling", "D5.Cached"]
                    .map(str::to_owned)
                    .to_vec(),
            ),
            (
                cold_key,
                ["D5.Previous", "D5.Fresh", "D5.Legacy"]
                    .map(str::to_owned)
                    .to_vec(),
            ),
            (busy_key, vec!["D5.Busy".to_owned()]),
            (blocked_key, vec!["D5.Blocked".to_owned()]),
        ];
        let units = prepare_wave_units(install, &receipts, facts);
        let (hot, cold, blocked) = (&units[0][1], &units[1][1], &units[3][1]);
        let hot_id = hot["id"].as_str().unwrap();
        let archive_digest = "b".repeat(64);
        let source = "c".repeat(40);
        let address = format!("lean-report-unit-v1-{hot_id}-{archive_digest}-101-{source}");
        let physical = prepare_wave_shard(
            install,
            "ready",
            &["D5.Physical".to_owned(), "D5.Cached".to_owned()],
        );
        let busy_shard = prepare_wave_shard(install, "busy", &["D5.Busy".to_owned()]);
        let modules: serde_json::Map<_, _> = target_rows
            .keys()
            .map(|name| {
                let path = format!("{}.lean", name.replace('.', "/"));
                let utility = (name == "D5.Fresh").then(|| json!({"claimModule": "Reg.Claim"}));
                (name.clone(), json!([path, ".lake/build", utility]))
            })
            .collect();
        // All selected compiler unit members have receipts. The inherited root
        // is still unavailable, so Legacy and Previous need their exact Report reads.
        let request = json!({
            "workers": 2, "shards_per_batch": 4, "targets": targets, "modules": modules,
            "available": [
                "D5.Blocked", "D5.Bridge", "D5.Busy", "D5.Cached", "D5.CachedSibling",
                "D5.Fresh", "D5.Legacy", "D5.Physical", "D5.Previous", "Reg.Claim"
            ],
            "exclude": ["D5.Busy"],
            "units": units,
            "cached": {(hot_key): address},
            "paired": {"ready": physical, "busy": busy_shard},
            "published": [], "previous": ["D5.Busy", "D5.Physical", "D5.Previous"],
            "legacy": ["D5.Busy", "D5.Legacy"],
            "facts": facts, "fact_parents": fact_parents
        });
        let expected = json!({
            "lanes": [{
                "modules": ["D5.Cached", "D5.Physical"], "owners": ["ready"],
                "unit_ids": {}, "read_units": [hot_key], "addresses": {(hot_id): address},
                "source_shards": [], "previous": ["D5.Physical"], "legacy": []
            }, {
                "modules": ["D5.Fresh", "D5.Legacy", "D5.Previous"], "owners": [], "units": [cold_key],
                "unit_ids": {(cold_key): cold["id"]}, "read_units": [], "addresses": {},
                "source_shards": [], "previous": ["D5.Previous"], "legacy": ["D5.Legacy"]
            }],
            "reuse": {
                "modules": {
                    "D5.Cached": ["D5/Cached.lean", ".lake/build", null],
                    "D5.Fresh": ["D5/Fresh.lean", ".lake/build", {"claimModule": "Reg.Claim"}],
                    "D5.Legacy": ["D5/Legacy.lean", ".lake/build", null],
                    "D5.Physical": ["D5/Physical.lean", ".lake/build", null],
                    "D5.Previous": ["D5/Previous.lean", ".lake/build", null]
                },
                "shards": {"ready": physical}, "cached": {}, "units": {(cold_key): cold, (hot_key): hot},
                "fact_parents": {
                    "D5.Fresh": {}, "D5.Legacy": {"D5.Root": root_fact},
                    "D5.Previous": {"D5.Root": root_fact}
                }
            },
            "observation": [4, 1, 2, 0]
        });
        check(&request, expected.clone());

        let mut invalid = request.clone();
        invalid["units"][1][1]["id"] = json!("D".repeat(64));
        reject("malformed writing unit ID", &invalid);
        invalid["units"][1][1]["id"] = cold["id"].clone();
        check(&invalid, expected.clone());

        for (case, field, value) in [
            ("zero workers", "workers", json!(0)),
            ("too many workers", "workers", json!(65)),
            ("zero shards per batch", "shards_per_batch", json!(0)),
            ("too many shards per batch", "shards_per_batch", json!(65)),
            ("unknown published shard", "published", json!(["missing"])),
            ("unknown cached unit", "cached", json!({"missing": address})),
            (
                "cached address with a different unit ID",
                "cached",
                json!({
                    (hot_key): format!("lean-report-unit-v1-{}-{archive_digest}-101-{source}", "0".repeat(64))
                }),
            ),
        ] {
            let mut invalid = request.clone();
            invalid[field] = value;
            reject(case, &invalid);
        }
        let mut invalid = request.clone();
        invalid["units"][2][0] = json!(cold_key);
        reject("duplicate receipt key", &invalid);
        let mut invalid = request.clone();
        invalid["units"][2][1]["members"] = json!(["D5.Fresh"]);
        reject("member shared by distinct units", &invalid);
        let mut invalid = request.clone();
        invalid["units"][1][1]["members"] =
            json!(["D5.Previous", "D5.Fresh", "D5.Legacy", "D5.Fresh"]);
        reject("duplicate member within a unit", &invalid);
        let mut invalid = request.clone();
        invalid["published"] = json!(["ready", "busy"]);
        invalid["paired"]["busy"]["members"] = json!(["D5.Busy", "D5.Cached"]);
        reject("member shared by published shards", &invalid);
        let mut invalid = request.clone();
        invalid["modules"]
            .as_object_mut()
            .unwrap()
            .remove("D5.Fresh");
        reject("missing module descriptor for an assigned member", &invalid);
        let mut invalid = request.clone();
        invalid["targets"]["D5.Root"]["deps"] = json!(["D5.Blocked"]);
        reject("cycle through a compiler-only dependency", &invalid);

        // The intermediate compiler is already present. The root completes
        // the dependency closure and allows the blocked unit to join the wave.
        let mut recovered = request;
        recovered["available"]
            .as_array_mut()
            .unwrap()
            .push(json!("D5.Root"));
        let mut expected = expected;
        expected["lanes"][1]["modules"] =
            json!(["D5.Blocked", "D5.Fresh", "D5.Legacy", "D5.Previous"]);
        expected["lanes"][1]["units"] = json!([blocked_key, cold_key]);
        expected["lanes"][1]["unit_ids"][blocked_key] = blocked["id"].clone();
        expected["reuse"]["modules"]["D5.Blocked"] =
            json!(["D5/Blocked.lean", ".lake/build", null]);
        expected["reuse"]["units"][blocked_key] = blocked.clone();
        expected["reuse"]["fact_parents"]["D5.Blocked"] = json!({"D5.Root": root_fact});
        let mut invalid = recovered.clone();
        invalid["facts"].as_object_mut().unwrap().remove("D5.Root");
        reject("missing fact key for an assigned unit's parent", &invalid);
        check(&recovered, expected);
    }

    fn prepare_wave(install: &Path) {
        let dir = tempfile::tempdir_in(install.parent().unwrap()).unwrap();
        let run = |extra: &[&str], input: &[u8]| {
            let child = Command::new(install.join(NAME))
                .arg("report-prepare-wave")
                .args(extra)
                .current_dir(dir.path())
                .env_clear()
                .env("PATH", "")
                .env("TMPDIR", dir.path())
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            finish(child, input)
        };
        let check = |request: &Value, expected: Value| {
            let out = run(&[], &serde_json::to_vec(request).unwrap());
            assert_eq!(out.status.code(), Some(0), "{out:?}");
            let body = out
                .stdout
                .strip_suffix(b"\n")
                .unwrap_or_else(|| panic!("missing response LF in {out:?}"));
            assert!(!body.contains(&b'\n') && !body.ends_with(b"\r"), "{out:?}");
            assert_eq!(serde_json::from_slice::<Value>(body).unwrap(), expected);
        };
        let reject = |case: &str, out: Output| {
            assert!(
                out.status.code().is_some_and(|code| code != 0),
                "{case}: {out:?}"
            );
            assert!(out.stdout.is_empty(), "{case}: {out:?}");
        };
        prepare_wave_published_reads(install, &check);
        prepare_wave_mixed_evidence(install, &check, &|case, request| {
            reject(case, run(&[], &serde_json::to_vec(request).unwrap()));
        });
        let mut pending = prepare_wave_request();
        pending["targets"]["D5.Pending"] = json!({"deps": [], "report_inputs": ["D5.Pending"]});
        pending["modules"]["D5.Pending"] = json!(["D5/Pending.lean", ".lake/build", null]);
        for bound in [1, 64] {
            pending["workers"] = json!(bound);
            pending["shards_per_batch"] = json!(bound);
            check(
                &pending,
                json!({
                    "lanes": [], "reuse": {"modules": {}, "shards": {}, "cached": {}, "units": {}},
                    "observation": [0, 0, 0, 0]
                }),
            );
        }
        reject("array request", run(&[], b"[]\n"));
        let doubled = format!("{pending}\n{pending}\n");
        reject("two request objects", run(&[], doubled.as_bytes()));
        reject(
            "extra command argument",
            run(&["extra"], &serde_json::to_vec(&pending).unwrap()),
        );
    }

    fn binding(source: &[u8], claim: Option<&str>) -> Vec<u8> {
        let materials = ZipWriter::new(Cursor::new(Vec::new()))
            .finish()
            .unwrap()
            .into_inner();
        binding_with_materials(source, claim, materials)
    }

    fn binding_with_materials(source: &[u8], claim: Option<&str>, materials: Vec<u8>) -> Vec<u8> {
        let hash = format!("{:x}", Sha256::digest(source));
        let evidence = claim.map(|digest| format!(
            r#", "utility_refutation": {{"claim_gid": "c", "claim_source_path": "C.lean", "claim_source_sha256": "{digest}", "is_closed_negation": true, "result_gid": "r"}}"#
        )).unwrap_or_default();
        let raw = format!(
            r#"{{"modules": [{{"declarations": [], "imports": [], "module": "A", "source_path": "A.lean", "source_sha256": "sha256:{hash}"{evidence}}}], "schema": "stratalint-raw-lean-report-v4"}}"#
        ) + "\n";
        let origin = json!({"module":"A","report_sha256":format!("{:x}",Sha256::digest(&raw)),
            "producer_sources_sha256":"a".repeat(64),"inspector_executable_sha256":"b".repeat(64),
            "input_projection":{"module":"A","schema":"stratalint-judge-input-projection-v1","inputs":[]}});
        let mut zip = ZipWriter::new(Cursor::new(Vec::new()));
        for (suffix, bytes) in [
            ("", raw.into_bytes()),
            (".materials.zip", materials),
            (".provenance.json", serde_json::to_vec(&origin).unwrap()),
        ] {
            zip.start_file(
                format!("raw-lean-report.json{suffix}"),
                SimpleFileOptions::default().compression_method(zip::CompressionMethod::Stored),
            )
            .unwrap();
            zip.write_all(&bytes).unwrap();
        }
        zip.finish().unwrap().into_inner()
    }

    fn encode(fingerprint: &str, entries: &[(&str, &[u8])]) -> Vec<u8> {
        let encoder = flate2::GzBuilder::new()
            .filename(fingerprint.as_bytes())
            .write(Vec::new(), flate2::Compression::default());
        let mut tar = tar::Builder::new(encoder);
        for &(path, data) in entries {
            let mut header = tar::Header::new_ustar();
            header.set_mode(0o644);
            header.set_size(data.len() as u64);
            tar.append_data(&mut header, path, data).unwrap();
        }
        tar.into_inner().unwrap().finish().unwrap()
    }

    fn shard(root: &Path, paths: &[String; 3], zip: &[u8], key: &str, second: Value) -> Value {
        let fingerprint = "f".repeat(64);
        let manifest =
            json!({"A":{"build":".","report":true,"paths":paths},"B":second}).to_string();
        let trace = json!({"depHash":key,"outputs":format!("{key}.zip")}).to_string();
        let bytes = encode(
            &fingerprint,
            &[
                ("shard-members.json", manifest.as_bytes()),
                (&paths[0], zip),
                (&paths[1], key.as_bytes()),
                (&paths[2], trace.as_bytes()),
                ("lean-inspector/modules/B.zip", zip),
                ("lean-inspector/modules/B.zip.hash", key.as_bytes()),
                ("lean-inspector/modules/B.zip.trace", trace.as_bytes()),
                ("lean-inspector/report-facts/B.json.gz", b"facts".as_slice()),
            ],
        );
        let digest = format!("{:x}", Sha256::digest(&bytes));
        let path = root.join("A.tar.gz-report");
        fs::write(&path, &bytes).unwrap();
        json!([
            path,
            bytes.len(),
            digest,
            fingerprint,
            ["A", "B"],
            ["A"],
            root.join("stage")
        ])
    }

    fn base_restore(root: &Path, install: &Path) {
        for authorized in [false, true] {
            let mut call = Command::new(install.join(NAME));
            call.arg("report-final-lane").env_clear().current_dir(root);
            if authorized {
                call.env("GITHUB_REPOSITORY","the-omega-institute/trureturing")
                    .env("GITHUB_REF","refs/heads/dev").env("GITHUB_REF_PROTECTED","true")
                    .env("GITHUB_EVENT_NAME","schedule").env("STRATALINT_CACHE_WRITES","true")
                    .env("GITHUB_WORKFLOW_REF","the-omega-institute/trureturing/.github/workflows/report-release-publish.yml@refs/heads/dev")
                    .env("GITHUB_RUN_ID","1").env("GITHUB_RUN_ATTEMPT","1")
                    .env("INPUT_OPERATION","finalize-lane").env("TRURETURING_REPORT_INSTALL_FD","1");
            }
            let denial = call.output().unwrap();
            let diagnostic = String::from_utf8_lossy(&denial.stderr);
            assert!(!denial.status.success() && denial.stdout.is_empty());
            assert!(
                diagnostic.contains(if authorized {
                    "invalid installation guard"
                } else {
                    "only the protected generation publisher"
                }),
                "{diagnostic}"
            );
        }
        let dir = root.join("final checkout");
        fs::create_dir(&dir).unwrap();
        let key = "e".repeat(64);
        let hash = "0123456789abcdef";
        let mathlib = "a".repeat(40);
        let inputs = json!([
            ["lean-module-shards-v1", "report"],
            mathlib,
            [["A", key], ["B", key]]
        ]);
        let fingerprint = format!("{:x}", Sha256::digest(inputs.to_string()));
        let paths =
            |n: &str| ["", ".hash", ".trace"].map(|s| format!("lean-inspector/modules/{n}.zip{s}"));
        let [a, b] = ["A", "B"].map(paths);
        let ma = json!({"build":".","report":true,"paths":a});
        let mb = json!({"build":".","report":true,"paths":b});
        let manifest = format!(r#"{{"B":{mb},"A":{ma}}}"#);
        let source = b"theorem sample : True := True.intro\n";
        let zip = binding(source, None);
        let trace = json!({"depHash":hash,"outputs":format!("{hash}.zip")}).to_string();
        let make_request = |manifest: &str, a_trace: &[u8], a_zip: &[u8]| {
            let data = encode(
                &fingerprint,
                &[
                    ("shard-members.json", manifest.as_bytes()),
                    (&a[0], a_zip),
                    (&a[1], hash.as_bytes()),
                    (&a[2], a_trace),
                    (&b[0], &zip),
                    (&b[1], hash.as_bytes()),
                    (&b[2], trace.as_bytes()),
                ],
            );
            let archive = dir.join("group.tar.gz");
            fs::write(&archive, &data).unwrap();
            json!({"archive":archive,"mathlib":mathlib,"keys":{"A":key,"B":key},
                "descriptor":{"bytes":data.len(),"sha256":format!("{:x}",Sha256::digest(&data)),
                    "artifact_kind":"report","members":["A","B"],"fingerprint":fingerprint},
                "modules":{"A":[key,"A.lean",null],"B":[key,"B.lean",null]}})
        };
        let request = |trace: &[u8]| make_request(&manifest, trace, &zip);
        let start = |op: &str, stdin: &str, mode: &str| {
            let mut child = Command::new(install.join(NAME))
                .arg("report-restore-base")
                .current_dir(&dir)
                .env_clear()
                .env("PATH", root)
                .env("INPUT_OPERATION", op)
                .env("READER", install.join(READER))
                .env("BAD_LAKE", mode)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            child
                .stdin
                .take()
                .unwrap()
                .write_all(stdin.as_bytes())
                .unwrap();
            child
        };
        let run = |op: &str, stdin: &str, bad_lake: bool| {
            start(op, stdin, if bad_lake { "1" } else { "0" })
                .wait_with_output()
                .unwrap()
        };
        let call = |r: &Value| run("finalize-lane", &r.to_string(), false);
        let rejected = |o: Output, reason: &str| {
            assert!(!o.status.success() && o.stdout.is_empty(), "{o:?}");
            assert!(String::from_utf8_lossy(&o.stderr).contains(reason), "{o:?}");
        };
        let live = dir.join(".lake/build");
        fs::write(dir.join("A.lean"), source).unwrap();
        fs::write(dir.join("B.lean"), source).unwrap();
        // A bad source path takes precedence over a broken materials ZIP,
        // but only once the member trace has passed.
        let broken = binding_with_materials(source, None, b"truncated".to_vec());
        let mut bad = make_request(&manifest, trace.as_bytes(), &broken);
        bad["modules"].as_object_mut().unwrap().remove("B");
        fs::remove_file(dir.join("A.lean")).unwrap();
        symlink("B.lean", dir.join("A.lean")).unwrap();
        rejected(call(&bad), "unsafe report source");
        fs::remove_file(dir.join("A.lean")).unwrap();
        fs::write(dir.join("A.lean"), source).unwrap();
        let failure = call(&bad);
        assert!(!failure.status.success() && failure.stdout.is_empty());
        assert!(!String::from_utf8_lossy(&failure.stderr).contains("unsafe report source"));
        assert!(!live.exists());
        // Even malformed manifest rows are checked in wire order.
        let malformed =
            r#"{"B":{"report":true,"build":".","report_facts":false},"A":{"report":false}}"#;
        rejected(
            call(&make_request(malformed, trace.as_bytes(), &zip)),
            "invalid report facts",
        );
        // B comes first in the manifest. Its ZIP refers to A. The next
        // member's trace must not mask the first binding failure.
        let mut r = request(b"{}");
        rejected(
            run("publish", &r.to_string(), false),
            "requires finalize-lane",
        );
        rejected(
            call(&r),
            "report differs from the current module or source: B",
        );
        r["modules"].as_object_mut().unwrap().remove("B");
        rejected(call(&r), "invalid Lake report trace");
        let mut r = request(trace.as_bytes());
        r["modules"].as_object_mut().unwrap().remove("B");
        // Stop the publisher after extraction, with its Lake reader
        // still waiting. No acknowledgement or staging tree may survive.
        for signal in [libc::SIGINT, libc::SIGTERM] {
            use std::{os::unix::process::ExitStatusExt, time::Duration};
            let ready = dir.join("reader-ready");
            let mut child = start("finalize-lane", &r.to_string(), "wait");
            let deadline = std::time::Instant::now() + Duration::from_secs(10);
            let mut sent = false;
            while child.try_wait().unwrap().is_none() {
                if std::time::Instant::now() >= deadline {
                    let _ = child.kill();
                    let _ = child.wait();
                    panic!("publisher did not stop during Lake verification");
                }
                if !sent && ready.exists() {
                    // SAFETY: our child is still unreaped and owns this PID.
                    assert_eq!(unsafe { libc::kill(child.id() as i32, signal) }, 0);
                    sent = true;
                }
                std::thread::sleep(Duration::from_millis(10));
            }
            let o = child.wait_with_output().unwrap();
            assert!(sent && o.stdout.is_empty(), "{o:?}");
            assert_eq!(o.status.signal(), Some(signal));
            fs::remove_file(ready).unwrap();
            assert_eq!(fs::read_dir(dir.join(".lake")).unwrap().count(), 0);
        }
        for change in 0..4 {
            let mut altered = r.clone();
            match change {
                0 => altered["keys"]["B"] = json!("f".repeat(64)),
                1 => altered["modules"]["A"][0] = json!("f".repeat(64)),
                2 => altered["descriptor"]["artifact_kind"] = json!("combined"),
                _ => altered["descriptor"]["sha256"] = json!("0".repeat(64)),
            }
            assert!(!call(&altered).status.success());
        }
        rejected(
            run("finalize-lane", &r.to_string(), true),
            "Lake report verification failed",
        );
        assert!(!live.exists());
        fs::create_dir_all(live.join("lean-inspector/modules")).unwrap();
        let sentinel = dir.join("sentinel");
        fs::write(&sentinel, b"untouched").unwrap();
        symlink(&sentinel, live.join(&a[2])).unwrap();
        fs::write(dir.join("A.lean"), b"changed").unwrap();
        rejected(
            call(&r),
            "report differs from the current module or source: A",
        );
        fs::write(dir.join("A.lean"), source).unwrap();
        rejected(
            run("finalize-lane", &r.to_string(), true),
            "Lake report verification failed",
        );
        rejected(
            call(&r),
            "unsafe local compiler artifact: lean-inspector/modules/A.zip.trace",
        );
        assert_eq!(fs::read(&sentinel).unwrap(), b"untouched");
        assert!(!live.join(&a[0]).exists() && !live.join(&a[1]).exists());
        fs::remove_file(live.join(&a[2])).unwrap();
        // Keep an earlier successful response when the next request fails.
        let o = run("finalize-lane", &format!("{r}\n{{}}\n"), false);
        assert!(!o.status.success());
        assert_eq!(o.stdout, b"[\"A\"]\n");
        assert_eq!(fs::read(live.join(&a[0])).unwrap(), zip);
        assert_eq!(fs::read(live.join(&a[1])).unwrap(), hash.as_bytes());
        assert_eq!(fs::read(live.join(&a[2])).unwrap(), trace.as_bytes());
        assert!(b.iter().all(|p| !live.join(p).exists()));
        assert_eq!(fs::read_dir(dir.join(".lake")).unwrap().count(), 1);
    }

    fn mock_lean(args: &[String]) {
        assert_eq!(args, ["--run", &env::var("READER").unwrap(), "--stream"]);
        for line in io::stdin().lock().lines() {
            let request: Value = serde_json::from_str(&line.unwrap()).unwrap();
            assert_eq!(
                request["traces"][0],
                format!("{}.trace", request["files"][0].as_str().unwrap())
            );
            if request["files"][0]
                .as_str()
                .unwrap()
                .ends_with("Broken.zip")
            {
                println!("null");
                return;
            }
            if let Ok(bad) = env::var("BAD_LAKE") {
                assert_eq!(request["localTraces"], json!([]));
                if bad == "wait" {
                    fs::write("reader-ready", []).unwrap();
                    continue;
                }
                if bad == "1" {
                    println!("[]");
                    continue;
                }
            }
            assert!(request["files"][0].as_str().unwrap().ends_with("/A.zip"));
            println!("[\"0123456789abcdef\"]");
        }
    }

    fn mock_git(args: &[String]) {
        let root = env::temp_dir();
        assert_eq!(env::current_dir().unwrap(), root.join("checkout"));
        assert!(io::stdin().lock().fill_buf().unwrap().is_empty());
        match args[0].as_str() {
            "rev-parse" => {
                assert_eq!(args, ["rev-parse", "--verify", "HEAD"]);
                println!("{}", "a".repeat(40));
            }
            "status" => {
                assert_eq!(
                    args,
                    [
                        "status",
                        "--porcelain=v1",
                        "--untracked-files=all",
                        "--",
                        "*.lean",
                        "lean-toolchain",
                        "*lake-manifest.json",
                        "*lakefile.toml",
                        "Meta/tools-release.json",
                        "lean-report-inputs.json",
                        "src/D5Checks/*.py",
                        "src/OmegaChecks/*.py",
                    ]
                );
                if Path::new("A.lean").exists() {
                    println!(" M A.lean");
                }
                if Path::new("new.lean").exists() {
                    println!("?? new.lean");
                }
            }
            _ => panic!("unexpected git request"),
        }
        // Record only validated calls. A panicking mock must not count as a refusal.
        let mut calls = fs::OpenOptions::new()
            .append(true)
            .open(root.join("calls"))
            .unwrap();
        writeln!(calls, "{}", args[0]).unwrap();
        if root.join(&args[0]).exists() {
            eprintln!("injected git failure");
            std::process::exit(128);
        }
    }

    fn publication(root: &Path, mut ask: impl FnMut(&str, Value, Value)) {
        let checkout = root.join("checkout");
        fs::create_dir(&checkout).unwrap();
        let head = "a".repeat(40);
        let rev = "b".repeat(40);
        let version = "v4.31.0-rc.1";
        let mathlib = json!({"name":"mathlib", "rev":rev, "inputRev":version});
        let manifest = checkout.join("lake-manifest.json");
        let clean = json!({"packages":[mathlib]}).to_string();
        fs::write(&manifest, &clean).unwrap();
        let request = json!([checkout, head, rev, version, null]);
        let calls = root.join("calls");
        let mut check = |request: &Value, expected: Value, trace: &str| {
            fs::write(&calls, []).unwrap();
            ask("report-publication", request.clone(), expected);
            assert_eq!(fs::read_to_string(&calls).unwrap(), trace, "{request}");
        };
        let both = "rev-parse\nstatus\n";
        check(&request, json!(head), both);
        for (lane, expected, trace) in [
            (json!([0, 1]), json!(head), both),
            (json!([1, 2]), json!(head), both),
            (json!([2, 2]), Value::Null, both),
            (json!([0, 0]), Value::Null, both),
            (json!([-1, 2]), Value::Null, ""),
        ] {
            let mut plan = request.clone();
            plan[4] = lane;
            check(&plan, expected, trace);
        }
        for (index, value) in [(1, json!(rev)), (2, json!(head)), (3, json!("v4.31.0"))] {
            let mut plan = request.clone();
            plan[index] = value;
            check(&plan, Value::Null, both);
        }
        fs::write(checkout.join("notes.txt"), []).unwrap();
        check(&request, json!(head), both);
        for file in ["A.lean", "new.lean"] {
            fs::write(checkout.join(file), []).unwrap();
            check(&request, Value::Null, both);
            fs::remove_file(checkout.join(file)).unwrap();
        }
        for (op, trace) in [("rev-parse", "rev-parse\n"), ("status", both)] {
            fs::write(root.join(op), []).unwrap();
            check(&request, Value::Null, trace);
            fs::remove_file(root.join(op)).unwrap();
            check(&request, json!(head), both);
        }
        for bad in [
            "{".to_owned(),
            json!({"packages":[]}).to_string(),
            json!({"packages":[mathlib, mathlib]}).to_string(),
        ] {
            fs::write(&manifest, bad).unwrap();
            check(&request, Value::Null, both);
        }
        fs::write(&manifest, clean).unwrap();
        check(&request, json!(head), both);

        let stable = "v4.35.0";
        let mut pinned = mathlib;
        pinned["inputRev"] = json!(stable);
        fs::write(&manifest, json!({"packages":[pinned]}).to_string()).unwrap();
        check(
            &json!([checkout, head, rev, stable, [0, 1]]),
            json!(head),
            both,
        );
    }

    fn reader(root: &Path, install: &Path) -> Child {
        Command::new(install.join(NAME))
            .arg("report-archive-checks")
            .env_clear()
            .env("PATH", root)
            .env("READER", install.join(READER))
            .env("TMPDIR", root)
            .current_dir(root)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap()
    }

    fn mirrors(mut ask: impl FnMut(&str, Value, Value)) {
        let key = "a1".repeat(32);
        let digest = format!("sha256:{key}");
        let other = format!("sha256:{}", "b2".repeat(32));
        let op = "report-mirrors";
        ask(op, json!([]), json!([{}, []]));
        let base = "lean-modules-0123456789abcdef0123456789abcdef01234567-report";
        let part = format!("{base}-part-2");
        let shard = "D5";
        let expected = json!({(shard): [part, 75, key]});
        let input = json!([
            [shard, base, "uploaded", 74, digest],
            [shard, base, "uploaded", true, digest],
            [shard, base, "uploaded", 75.0, digest],
            [shard, base, "draft", 75, digest],
            [shard, base, "uploaded", 75, key],
            [shard, base, "uploaded", 75, format!("sha256:{key}0")],
            [shard, base, "uploaded", 75, format!("sha256é{key}")],
            [
                shard,
                base,
                "uploaded",
                75,
                format!("sha256:{}", key.to_uppercase())
            ],
            [shard, part, "uploaded", 75, digest],
            [shard, base, "uploaded", 75, digest],
            [shard, base, "uploaded", 74, other],
            ["empty", base, "uploaded", 75, null]
        ]);
        ask("candidates", input.clone(), expected.clone());
        ask(op, input.clone(), json!([expected, []]));
        for (first, second) in [(&digest, &other), (&other, &digest)] {
            let mut rows = input.as_array().unwrap().clone();
            rows.extend([
                json!(["Z", base, "uploaded", 75, first]),
                json!(["Z", part, "uploaded", 75, second]),
                json!(["Z", base, "uploaded", 75, first]),
                json!(["A", part, "uploaded", 76, first]),
                json!(["A", base, "uploaded", 75, first]),
                json!(["A", part, "uploaded", 76, first]),
            ]);
            ask(op, json!(rows), json!([expected, ["A", "Z"]]));
            ask("candidates", json!(rows), expected.clone());
        }
        // A new request can select a previously disputed group.
        ask(
            op,
            json!([["Z", base, "uploaded", 75, digest]]),
            json!([{"Z": [base, 75, key]}, []]),
        );
    }

    fn early_groups(mut ask: impl FnMut(&str, Value, Value)) {
        let source = "1".repeat(40);
        let mathlib = "2".repeat(40);
        let [a, b, c, d, e] = ["a", "b", "c", "d", "e"].map(|s| s.repeat(64));
        // Fixed Report fingerprints cover the archived keys, including unrequested C.
        let abc = "b4a948b1d11ec343b958bab34026c84e5f8a10d8de8965a96534632b5d6cb486";
        let cd = "e92f5d690f6fbaa9bba8317bc24a01ae944a8769594169552f11cfba2ccf5447";
        let abc_asset = format!("early-report-{abc}.tar.gz");
        let cd_asset = format!("early-report-{cd}.tar.gz");
        ask(
            "report-fingerprint",
            json!([mathlib, [["C", c], ["A", a], ["B", b]]]),
            json!(abc),
        );

        let layout = json!({
            "schema": "report-progress-v1", "source": source, "mathlib": mathlib,
            "groups": [
                ["Z", {"members": {"C": c, "A": a, "B": b},
                       "fingerprint": abc, "asset": abc_asset}],
                ["A", {"members": {"D": d, "C": c}, "fingerprint": cd, "asset": cd_asset}]
            ]
        });
        let wanted = json!({"D": d, "B": b, "A": a});
        let expected = json!([
            ["Z", {"asset": abc_asset, "key": abc_asset, "artifact_kind": "report",
                   "fingerprint": abc, "members": ["A", "B", "C"]}, ["A", "B"]],
            ["A", {"asset": cd_asset, "key": cd_asset, "artifact_kind": "report",
                   "fingerprint": cd, "members": ["C", "D"]}, ["D"]]
        ]);
        let mut check = |layout: &Value, wanted: &Value, expected: Value| {
            let request = json!([layout, source, mathlib, wanted]);
            ask("report-early-groups", request, expected);
        };
        check(&layout, &wanted, expected.clone());
        check(&layout, &json!({}), json!([]));
        let mut changed = expected.clone();
        changed[0][2] = json!(["A"]);
        check(&layout, &json!({"A": a, "B": e, "D": d}), changed);

        // A Mathlib mismatch skips the rows only after the header passes.
        let mut other = layout.clone();
        other["mathlib"] = json!(source);
        other["groups"][0][1]["members"] = json!({});
        check(&other, &wanted, json!([]));
        let error = |message: &str| json!({"error": message});
        let invalid = error("invalid early report layout");
        check(&Value::Null, &wanted, invalid.clone());
        for (field, value) in [
            ("schema", json!("report-progress-v2")),
            ("source", json!(mathlib)),
            ("groups", json!({})),
        ] {
            let mut bad = other.clone();
            bad[field] = value;
            check(&bad, &wanted, invalid.clone());
        }

        let mut bad = layout.clone();
        for members in [json!({}), json!([["D", d]])] {
            bad["groups"][1][1]["members"] = members;
            check(&bad, &json!({}), error("invalid early report members"));
        }
        // Stale D does not select the row. A hit on D validates every sibling.
        bad["groups"][1][1]["asset"] = json!("wrong.tar.gz");
        let stale = json!({"A": a, "B": b, "D": e});
        for members in [json!({"D": d, "C..X": c}), json!({"D": d, "C": "BAD"})] {
            bad["groups"][1][1]["members"] = members;
            check(&bad, &stale, json!([expected[0]]));
            check(&bad, &wanted, error("invalid early report input map"));
        }

        // A bad second group must never publish the first, even when both match C.
        let overlap = json!({"A": a, "B": b, "C": c, "D": d});
        let mismatch = error("early report fingerprint or asset differs from its input map");
        for (field, value) in [("fingerprint", json!(abc)), ("asset", json!(abc_asset))] {
            let mut bad = layout.clone();
            bad["groups"][1][1][field] = value;
            check(&bad, &overlap, mismatch.clone());
        }
        let mut revised = layout.clone();
        revised["groups"][1][1]["members"]["C"] = json!(e);
        check(&revised, &wanted, mismatch);
        check(
            &layout,
            &overlap,
            error("a requested report belongs to multiple early shards"),
        );

        // Only the second group matches C after its archive and current key change.
        let updated = "2c431924914b63c526c2683709c164805b34da900564840ec8e23225c781de52";
        let asset = format!("early-report-{updated}.tar.gz");
        revised["groups"][1][1]["fingerprint"] = json!(updated);
        revised["groups"][1][1]["asset"] = json!(asset);
        let mut selected = expected.clone();
        selected[1] = json!(["A", {"asset": asset, "key": asset, "artifact_kind": "report",
                                  "fingerprint": updated, "members": ["C", "D"]}, ["C", "D"]]);
        let current = json!({"A": a, "B": b, "C": e, "D": d});
        check(&revised, &current, selected);
        check(&layout, &wanted, expected);
    }

    fn replay(root: &Path, install: &Path) {
        let mut child = reader(root, install);
        let mut input = child.stdin.take().unwrap();
        let mut output = BufReader::new(child.stdout.take().unwrap());
        let mut ask = |op: &str, request: Value, expected: Value| {
            writeln!(input, "{}", json!([op, request])).unwrap();
            let mut line = String::new();
            output.read_line(&mut line).unwrap();
            assert_eq!(
                serde_json::from_str::<Value>(&line).unwrap(),
                expected,
                "{op} {request}"
            );
        };
        mirrors(&mut ask);
        early_groups(&mut ask);
        // Each failed diagnostic must leave the publisher ready for the next line.
        let missing = "report-repair-missing";
        let prefix = "published compiler prerequisite unavailable: ";
        ask(missing, json!(null), Value::Null);
        ask(missing, json!(["D5.A"]), Value::Null);
        for message in [
            "published compiler prerequisite unavailable",
            "published compiler prerequisite unavailable:D5.A",
            "Published compiler prerequisite unavailable: D5.A",
            "published compiler prerequisite unavailable:  D5.A",
        ] {
            ask(missing, json!(message), json!(false));
        }
        for invalid in ["", ".A", "A.", "A..B", "A:B", "A.β", "A\n", "A\0B"] {
            ask(missing, json!(format!("{prefix}{invalid}")), json!(false));
        }
        for name in ["0.-", "-A.2", "D5.A_B"] {
            ask(missing, json!(format!("{prefix}{name}")), json!(name));
        }
        // The host can recover from a reader fault, so check the installed
        // reader's own replies before any caller-side fallback or deduplication.
        let members = "report-repair-members";
        let observations = json!([
            ["Z", true, true],
            ["A", true, false],
            ["A", false, true],
            ["B", false, false],
        ]);
        ask(members, json!(["A", observations]), json!(false));
        ask(members, json!(["Z", observations]), json!(["Z"]));
        ask(members, json!(["A", []]), json!(false));
        ask(
            members,
            json!(["A", [["A", true, true], ["B", true, 1]]]),
            Value::Null,
        );
        ask(
            members,
            json!([
                "A",
                [
                    ["Z", true, true],
                    ["A", false, true],
                    ["A", true, true],
                    ["B", true, false],
                    ["Z", true, true],
                    ["C", true, true]
                ]
            ]),
            json!(["Z", "A", "Z", "C"]),
        );
        ask(
            members,
            json!(["M.é", [["M.e\u{301}", true, true]]]),
            json!(false),
        );
        ask(
            members,
            json!(["M.é", [["M.e\u{301}", true, true], ["M.é", true, true]]]),
            json!(["M.e\u{301}", "M.é"]),
        );
        ask(
            "report-phase",
            json!([
                "backlog",
                [
                    ["new", "old", "base"],
                    ["base", "old", "new", "side"],
                    "base"
                ]
            ]),
            json!(["old", "new"]),
        );
        ask(
            "report-phase",
            json!(["release", ["staged", true, "published"]]),
            json!("ready"),
        );
        ask(
            "report-unit-writes",
            json!([[[["A"], []], [["B"], []]], ["A"], []]),
            json!([[0]]),
        );
        // Skip an unreadable facts column only when its reports are missing.
        // A bad name after a missing name still invalidates the entire column.
        let mut units = vec![json!([["absent"], null])];
        for _ in 0..33 {
            units.push(json!([["A", "A"], ["F"]]));
            units.push(json!([[], ["other"]]));
        }
        let expected: Vec<_> = (1..67).step_by(2).collect();
        let setup = json!([units, ["A"], ["F"]]);
        let plan = json!(expected.chunks(16).collect::<Vec<_>>());
        ask("report-unit-writes", setup.clone(), plan.clone());
        ask(
            "report-backfill-units",
            setup.clone(),
            json!({"plan": plan, "expected": expected}),
        );
        units.extend([json!([["absent", 0], []]), json!(null)]);
        let broken = json!([units, ["A"], ["F"]]);
        let partial = json!({"batches": [&expected[..16], &expected[16..32]], "error_at": 67});
        ask("report-unit-writes", broken.clone(), partial.clone());
        ask(
            "report-backfill-units",
            broken,
            json!({"plan": partial, "expected": null}),
        );
        ask("report-unit-writes", setup, plan);
        publication(root, &mut ask);
        let stage = root.join("stage");
        let live = root.join("live");
        let modules = "lean-inspector/modules";
        let files = ["A.zip", "A.zip.hash", "A.zip.trace"].map(|n| format!("{modules}/{n}"));
        fs::create_dir(&live).unwrap();
        let report = stage.join(modules).join("A.zip");
        let source = root.join("A.lean");
        let text = b"theorem sample : True := True.intro\n";
        fs::write(&source, text).unwrap();
        let zip = binding(text, None);
        let key = "0123456789abcdef";
        // The reader validates B even when this request only extracts A.
        let second = [
            "lean-inspector/modules/B.zip",
            "lean-inspector/modules/B.zip.hash",
            "lean-inspector/modules/B.zip.trace",
            "lean-inspector/report-facts/B.json.gz",
        ];
        let valid = json!({"build":".","report":true,"report_facts":true,
            "paths":[second[3], second[1], second[0], second[2]]});
        for change in 0..6 {
            let mut bad = valid.clone();
            match change {
                0 => {
                    bad.as_object_mut().unwrap().remove("report_facts");
                }
                1 => bad["report_facts"] = json!(false),
                2 => bad["paths"] = json!(&second[..3]),
                3 => bad["paths"][0] = json!("lean-inspector/report-facts/A.json.gz"),
                4 => bad["paths"][1] = json!(second[0]),
                _ => bad["paths"].as_array_mut().unwrap().push(json!(second[3])),
            }
            let request = shard(root, &files, &zip, key, bad);
            ask(
                "report-shard",
                request,
                json!({"error":"invalid report shard"}),
            );
            assert!(!stage.exists());
        }
        let request = shard(root, &files, &zip, key, valid);
        for index in [2, 3] {
            let mut bad = request.clone();
            bad[index] = json!("0".repeat(64));
            ask("report-shard", bad, json!({"error":"invalid report shard"}));
            assert!(!stage.exists());
        }
        ask(
            "report-shard",
            request.clone(),
            json!({"members":{"A":files},"proofs":{}}),
        );
        assert!(second.iter().all(|p| !stage.join(p).exists()));
        let other = root.join("stage-b");
        let mut subset = request;
        subset[5] = json!(["B"]);
        subset[6] = json!(other);
        ask(
            "report-shard",
            subset,
            json!({"members":{"B":second},"proofs":{}}),
        );
        assert!(files.iter().all(|p| !other.join(p).exists()));
        let mut wrong = second;
        wrong[3] = "lean-inspector/report-facts/A.json.gz";
        // All files exist. A bad install must fail on ownership alone.
        fs::write(other.join(wrong[3]), b"other facts").unwrap();
        ask(
            "report-conflicts",
            json!([live,other,{"B":wrong},[]]),
            json!([["B"], wrong]),
        );
        ask(
            "report-install",
            json!([live,other,{"B":wrong},[]]),
            Value::Null,
        );
        assert!(live.read_dir().unwrap().next().is_none());
        ask(
            "report-install",
            json!([live,other,{"B":second},[]]),
            json!(["B"]),
        );
        // Unlike manifest arrays, installation requests already denote sets.
        let mut repeated = second.to_vec();
        repeated.push(second[0]);
        ask(
            "report-install",
            json!([live,other,{"B":repeated},[]]),
            json!(["B"]),
        );
        assert!(!live.join(wrong[3]).exists());
        assert_eq!(fs::read(live.join(second[3])).unwrap(), b"facts");
        assert_eq!(fs::read(&report).unwrap(), zip);
        let check = json!([root, report, "A", "A.lean", null]);
        ask("report-source", check.clone(), json!(true));
        fs::write(&source, b"changed").unwrap();
        ask("report-source", check.clone(), json!(false));
        fs::write(&source, text).unwrap();
        fs::write(&report, &zip[..zip.len() - 8]).unwrap();
        ask("report-source", check.clone(), json!(false));
        fs::write(&report, &zip).unwrap();
        let claim = root.join("C.lean");
        let digest = format!("sha256:{:x}", Sha256::digest(b"claim"));
        let bound = json!([root, report, "A", "A.lean", {
            "resultModule":"A","modulePath":"A.lean","claimGid":"c",
            "claimSourcePath":"C.lean","claimSourceSha256":digest,"resultGid":"r"
        }]);
        fs::write(&claim, b"claim").unwrap();
        ask("report-source", bound.clone(), json!(false));
        fs::write(&report, binding(text, Some(&digest))).unwrap();
        ask("report-source", check.clone(), json!(false));
        ask("report-source", bound.clone(), json!(true));
        for key in [
            "claimGid",
            "claimSourcePath",
            "claimSourceSha256",
            "resultGid",
        ] {
            let mut bad = bound.clone();
            bad[4].as_object_mut().unwrap().remove(key);
            ask("report-source", bad.clone(), json!(false));
            for value in [Value::Null, json!(false), json!("x")] {
                bad[4][key] = value;
                ask("report-source", bad.clone(), json!(false));
            }
        }
        fs::write(&claim, b"stale").unwrap();
        ask("report-source", bound.clone(), json!(false));
        fs::write(&claim, b"claim").unwrap();
        ask("report-source", bound, json!(true));
        fs::write(&report, &zip).unwrap();
        ask("report-source", check, json!(true));
        ask(
            "report-traces",
            json!([stage, live, ["A"], false]),
            json!([{"A":key},[],[]]),
        );
        let hashes = json!([root,stage,live,{"A":key},[],[]]);
        let script = install.join(READER);
        let saved = root.join("held");
        fs::rename(&script, &saved).unwrap();
        ask("report-hash-stream", hashes.clone(), Value::Null);
        fs::rename(saved, script).unwrap();
        ask("report-hash-stream", hashes.clone(), json!([]));
        ask(
            "report-hash-stream",
            json!([root,stage,live,{"Broken":key},[],[]]),
            Value::Null,
        );
        ask("report-hash-stream", hashes, json!([]));
        let install_request = json!([live,stage,{"A":files},[]]);
        fs::create_dir_all(live.join(modules)).unwrap();
        let existing = live.join(&files[0]);
        fs::write(&existing, b"other").unwrap();
        ask("report-install", install_request.clone(), json!([]));
        assert_eq!(fs::read(&existing).unwrap(), b"other");
        fs::remove_file(&existing).unwrap();
        ask("report-install", install_request, json!(["A"]));
        assert_eq!(fs::read(&existing).unwrap(), zip);
        drop(input);
        let end = child.wait_with_output().unwrap();
        assert!(end.status.success() && end.stderr.is_empty(), "{end:?}");
    }

    pub fn run() {
        let args: Vec<_> = env::args().collect();
        let tool = Path::new(&args[0]).file_name().unwrap().to_str().unwrap();
        if env::var_os(super::worker_baseline::MOCK).is_some() {
            return super::worker_baseline::mock(tool, &args[1..]);
        }
        if env::var_os(super::session::MOCK).is_some() {
            return super::session::mock(tool, &args[1..]);
        }
        match tool {
            "node" | "mise" | "chrono-ci" => return super::handoff::mock(tool, &args[1..]),
            "gh" if env::var_os(super::handoff::MOCK).is_some() => {
                return super::handoff::mock(tool, &args[1..]);
            }
            "curl" => return super::deployment::curl(&args[1..]),
            "gh" if env::var_os(super::dispatch::MOCK).is_some() => {
                return super::dispatch::gh(&args[1..]);
            }
            "gh" | "compiler-publication" if env::var_os(super::poll::MOCK).is_some() => {
                return super::poll::mock(tool, &args[1..]);
            }
            "gh" => return super::deployment::gh(&args[1..]),
            "lean" => return mock_lean(&args[1..]),
            "git" => return mock_git(&args[1..]),
            _ => {}
        }
        let temp = tempfile::tempdir().unwrap();
        let root = &temp.path().canonicalize().unwrap();
        let install = package(root);
        invalid_sibling(root);
        commands(&install);
        super::catalog::check(&install);
        super::units::check(&install);
        super::deployment::check(root, &install.join(NAME));
        super::dispatch::check(root, &install);
        super::handoff::check(root, &install);
        super::checkout::installed(&install);
        super::session::installed(&install);
        super::availability::installed(&install);
        super::inheritance::installed(&install);
        super::warm::installed(&install);
        super::worker_baseline::installed(&install);
        super::worker_parent::check(&install);
        super::final_operand::check(&install);
        super::owner_layout::installed(&install);
        super::poll::check(root, &install);
        inherited_facts(&install);
        prepare_wave(&install);
        for name in ["lean", "git"] {
            symlink(env::current_exe().unwrap(), root.join(name)).unwrap();
        }
        base_restore(root, &install);
        replay(root, &install);
        assert_ne!(
            fs::metadata(install.join(NAME))
                .unwrap()
                .permissions()
                .mode()
                & 0o111,
            0
        );
    }
}
