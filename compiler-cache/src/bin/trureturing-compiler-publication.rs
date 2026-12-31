//! Publication, verification and recovery for compiler and Report jobs.

#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

#[path = "../git_inventory.rs"]
mod git_inventory;

#[path = "../publication_policy.rs"]
mod publication_policy;

#[path = "../publication_bytes.rs"]
mod publication_bytes;

#[path = "../receipt_selection.rs"]
mod receipt_selection;

#[path = "../publication_io.rs"]
mod publication_io;

#[path = "../publication_files.rs"]
mod publication_files;

#[path = "../unique_json.rs"]
mod unique_json;

#[path = "../module_publication.rs"]
mod module_publication;

#[path = "../module_promotion.rs"]
mod module_promotion;

#[path = "../assigned_units.rs"]
mod assigned_units;

#[path = "../operation_budget.rs"]
mod operation_budget;

#[path = "../report_glob.rs"]
mod report_glob;

#[path = "../report_selection.rs"]
mod report_selection;

#[path = "../utility_inputs.rs"]
mod utility_inputs;

#[path = "../lean_imports.rs"]
mod lean_imports;

#[path = "../utility_snapshot.rs"]
mod utility_snapshot;
#[path = "../utility_workspace.rs"]
mod utility_workspace;

#[path = "../compiler_children.rs"]
mod compiler_children;
#[path = "../compiler_controller.rs"]
mod compiler_controller;
#[path = "../compiler_dispatch.rs"]
mod compiler_dispatch;
#[path = "../compiler_jobs.rs"]
mod compiler_jobs;
#[path = "../compiler_matrix.rs"]
mod compiler_matrix;
#[path = "../compiler_pending.rs"]
mod compiler_pending;
#[path = "../compiler_pin.rs"]
mod compiler_pin;
#[path = "../compiler_ready.rs"]
mod compiler_ready;
#[path = "../compiler_receipts.rs"]
mod compiler_receipts;
#[path = "../compiler_status.rs"]
mod compiler_status;
#[path = "../compiler_transport.rs"]
mod compiler_transport;
#[path = "../inspector_batch.rs"]
mod inspector_batch;
#[path = "../inspector_child.rs"]
mod inspector_child;
#[path = "../inspector_chunk.rs"]
mod inspector_chunk;
#[path = "../inspector_compact.rs"]
mod inspector_compact;
#[path = "../../../tools/compiled-judge-runtime/src/inspector_directory.rs"]
mod inspector_directory;
#[path = "../../../tools/compiled-judge-runtime/src/inspector_material.rs"]
mod inspector_material;
#[path = "../inspector_materials.rs"]
mod inspector_materials;
#[path = "../inspector_module.rs"]
mod inspector_module;
#[cfg(test)]
#[path = "../../../tools/compiled-judge-runtime/src/inspector_origin.rs"]
mod inspector_origin;
#[path = "../inspector_prepare.rs"]
mod inspector_prepare;
#[path = "../../../tools/compiled-judge-runtime/src/inspector_rows.rs"]
mod inspector_rows;
#[path = "../inspector_spool.rs"]
mod inspector_spool;
#[path = "../inspector_zip.rs"]
mod inspector_zip;
#[path = "../pin_selection.rs"]
mod pin_selection;
#[path = "../pin_transport.rs"]
mod pin_transport;
#[path = "../report_backlog.rs"]
mod report_backlog;
#[path = "../report_command.rs"]
mod report_command;
#[path = "../report_follow.rs"]
mod report_follow;
#[path = "../report_parents.rs"]
mod report_parents;
#[path = "../report_pin.rs"]
mod report_pin;
#[path = "../report_plan_archive.rs"]
mod report_plan_archive;
#[path = "../report_plan_job.rs"]
mod report_plan_job;
#[path = "../report_publication.rs"]
mod report_publication;
#[path = "../report_shard_pack.rs"]
mod report_shard_pack;
#[path = "../report_shard_projection.rs"]
mod report_shard_projection;
#[path = "../report_shard_verify.rs"]
mod report_shard_verify;

#[path = "../compiler_archive.rs"]
mod compiler_archive;
#[path = "../compiler_checkout.rs"]
mod compiler_checkout;
#[path = "../compiler_imports.rs"]
mod compiler_imports;
#[path = "../compiler_layout.rs"]
mod compiler_layout;
#[path = "../compiler_legacy.rs"]
mod compiler_legacy;
#[path = "../compiler_recovery.rs"]
mod compiler_recovery;
#[path = "../compiler_schedule.rs"]
mod compiler_schedule;
#[path = "../compiler_selection.rs"]
mod compiler_selection;
#[path = "../compiler_workers.rs"]
mod compiler_workers;
#[path = "../compiler_writer.rs"]
mod compiler_writer;
#[path = "../../../tools/shared/maintenance.rs"]
mod maintenance;
#[path = "../../../tools/shared/scoped_install.rs"]
mod scoped_install;

#[path = "../module_page.rs"]
mod module_page;

#[path = "../custom_v4.rs"]
mod custom_v4;

#[path = "../public_preflight.rs"]
mod public_preflight;

#[path = "../write_snapshot.rs"]
mod write_snapshot;

#[path = "../observer_io.rs"]
mod observer_io;

#[path = "../catalog_rate.rs"]
mod catalog_rate;

#[path = "../catalog_transport.rs"]
mod catalog_transport;

#[path = "../layer.rs"]
mod layer;
#[path = "../layer_build.rs"]
mod layer_build;

#[path = "../progress.rs"]
mod progress;
#[path = "../progress_archive.rs"]
mod progress_archive;
#[path = "../progress_scan.rs"]
mod progress_scan;

#[path = "../release_catalog.rs"]
mod release_catalog;

#[path = "../staged_asset.rs"]
mod staged_asset;
#[path = "../staged_compiler.rs"]
mod staged_compiler;

#[path = "../report_pair.rs"]
mod report_pair;
#[path = "../shard_plan.rs"]
mod shard_plan;

#[path = "../report_matrix.rs"]
mod report_matrix;

#[path = "../source_graph.rs"]
mod source_graph;

#[path = "../module_settings.rs"]
mod module_settings;

#[path = "../compiler_keys.rs"]
mod compiler_keys;
#[path = "../legacy_discovery.rs"]
mod legacy_discovery;
#[path = "../legacy_keys.rs"]
mod legacy_keys;
#[path = "../legacy_receipt.rs"]
mod legacy_receipt;

#[path = "../sparse_base.rs"]
mod sparse_base;
#[path = "../sparse_identity.rs"]
mod sparse_identity;
#[path = "../sparse_inputs.rs"]
mod sparse_inputs;
#[path = "../sparse_manifest.rs"]
mod sparse_manifest;
#[path = "../sparse_select.rs"]
mod sparse_select;

#[path = "../cold_support.rs"]
mod cold_support;

// This Cargo integration suite runs the publication binary with release fixtures.
#[cfg(verus_keep_ghost)]
#[path = "../../tests/publication.rs"]
mod publication_fixtures;

#[cfg(verus_keep_ghost)]
#[path = "../../tests/staged_compiler.rs"]
mod staged_compiler_fixtures;

#[cfg(verus_keep_ghost)]
#[path = "../../tests/compiler_checkout.rs"]
mod compiler_checkout_fixtures;

#[cfg(verus_keep_ghost)]
#[path = "../../tests/fixtures/inspector.rs"]
mod inspector_fixtures;

#[cfg(verus_keep_ghost)]
#[path = "../../tests/fixtures/worker.rs"]
mod worker_fixtures;

// The installed-package regressions execute these external inputs in Cargo.
#[cfg(verus_keep_ghost)]
#[path = "../../tests/package_replays.rs"]
mod package_replays;

#[cfg(test)]
#[test]
fn selects_the_numeric_release_operation_budget() {
    use operation_budget::operation_timeout;

    assert_eq!(operation_timeout(None), Some(1800));
    for (input, seconds) in [
        (b"1".as_slice(), 1),
        (b"00001", 1),
        (b"21600", 21600),
        (b"00021600", 21600),
    ] {
        assert_eq!(operation_timeout(Some(input)), Some(seconds));
    }
    for input in [
        b"".as_slice(),
        b"0",
        b"00000",
        b"21601",
        b"99999999999999999999",
        b"+1",
        b"1\n",
        "１".as_bytes(),
        &[0xff],
    ] {
        assert_eq!(operation_timeout(Some(input)), None);
    }
    let leading_zeros = format!("{}1", "0".repeat(5000));
    assert_eq!(operation_timeout(Some(leading_zeros.as_bytes())), Some(1));
}

use publication_policy as policy;
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, de::DeserializeOwned};
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::ffi::OsString;
#[cfg(not(verus_keep_ghost))]
use std::fs::{self, File};
#[cfg(not(verus_keep_ghost))]
use std::io::{self, BufReader};
#[cfg(not(verus_keep_ghost))]
use std::path::Path;
#[cfg(not(verus_keep_ghost))]
use std::process::{Command, ExitCode};

#[cfg(not(verus_keep_ghost))]
const PLAN_ASSET: &str = "compiler-plan-v2.json";
#[cfg(not(verus_keep_ghost))]
const INDEX_ASSET: &str = "index.json";
#[cfg(not(verus_keep_ghost))]
const INPUT_PATHS: &[&str] = &[
    "*.lean",
    "lean-toolchain",
    "*lake-manifest.json",
    "*lakefile.toml",
    "Meta/tools-release.json",
    "lean-report-inputs.json",
    "src/D5Checks/*.py",
    "src/OmegaChecks/*.py",
];

#[cfg(not(verus_keep_ghost))]
use publication_io::{Failure, Result, finish, request, unsupported};

#[cfg(not(verus_keep_ghost))]
type Environment = (String, Vec<String>, String);

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Platform {
    system: String,
    machine: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Manifest {
    packages: Vec<Package>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Package {
    name: String,
    rev: Option<String>,
}

#[cfg(not(verus_keep_ghost))]
fn environment(root: &Path, platform: Platform) -> Result<Environment> {
    let overrides = ["LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_OPTS"]
        .map(|name| std::env::var_os(name).unwrap_or_default());
    let [path, src_path, sysroot, opts] =
        overrides.each_ref().map(|value| value.as_encoded_bytes());
    if !policy::unoverridden(path, src_path, sysroot, opts) {
        return Err("overridden compiler environment".into());
    }
    let manifest: Manifest = read(&root.join("lake-manifest.json"))?;
    let names: Vec<_> = manifest
        .packages
        .iter()
        .map(|p| p.name.as_bytes())
        .collect();
    let revision = policy::resolved_mathlib(&names)
        .and_then(|i| manifest.packages[i].rev.as_deref())
        .filter(|rev| policy::commit_id(rev.as_bytes()))
        .ok_or("invalid resolved mathlib revision")?;
    let machine = platform.machine.to_lowercase();
    let machine = match machine.as_str() {
        "aarch64" => "arm64",
        "x86_64" | "amd64" => "x64",
        machine => machine,
    };
    let host = format!("{}-{machine}", platform.system.to_lowercase());
    let partitions = match host.as_str() {
        "darwin-arm64" | "linux-arm64" => vec![
            format!("{revision}/darwin-arm64"),
            format!("{revision}/linux-arm64"),
        ],
        _ => vec![format!("{revision}/{host}")],
    };
    let elan = std::env::var_os("ELAN_TOOLCHAIN").unwrap_or_default();
    Ok((
        fs::read_to_string(root.join("lean-toolchain"))?
            .trim()
            .to_owned(),
        partitions,
        elan.into_string().map_err(|_| "invalid ELAN_TOOLCHAIN")?,
    ))
}

#[cfg(not(verus_keep_ghost))]
fn git(root: &Path, command: &[&str], paths: &[&str]) -> Result<String> {
    let output = Command::new("git")
        .arg("--no-optional-locks")
        .arg("-C")
        .arg(root)
        .args(command)
        .args(paths)
        .output()?;
    if !output.status.success() {
        return Err(format!(
            "git {}: {}",
            command[0],
            String::from_utf8_lossy(&output.stderr).trim()
        )
        .into());
    }
    Ok(String::from_utf8(output.stdout)?.trim().to_owned())
}

#[cfg(not(verus_keep_ghost))]
fn input_status(root: &Path) -> Result<String> {
    git(
        root,
        &["status", "--porcelain=v1", "--untracked-files=all", "--"],
        INPUT_PATHS,
    )
}

#[cfg(not(verus_keep_ghost))]
fn read<T: DeserializeOwned>(path: &Path) -> Result<T> {
    Ok(serde_json::from_reader(BufReader::new(File::open(path)?))?)
}

#[cfg(not(verus_keep_ghost))]
fn run(args: &[OsString]) -> Result<Value> {
    match args {
        [command, tip, budget, lower @ ..] if command == "report-history" && lower.len() <= 1 => {
            let tip = tip.to_str().ok_or("invalid Report tip")?;
            let marker = lower
                .first()
                .map(|s| s.to_str().ok_or("invalid Report marker"))
                .transpose()?;
            let millis = budget
                .to_str()
                .ok_or("invalid history budget")?
                .parse::<u32>()?;
            if millis == 0 {
                return Err("Report history deadline exhausted".into());
            }
            let comparison =
                unique_json::decode(io::read_to_string(io::stdin().lock())?.as_bytes())?;
            let range = pin_transport::runtime::report_history(
                tip,
                marker,
                &comparison,
                std::time::Duration::from_millis(millis.into()),
            )?;
            Ok(serde_json::to_value(range)?)
        }
        [command, ..] if command == "report-history" => Err(
            "usage: trureturing-compiler-publication report-history TIP REMAINING_MS [MARKER]"
                .into(),
        ),
        [command, source, run, attempt] if command == "verify-report-parent" => {
            let source = source.to_str().ok_or("invalid report source")?;
            let run = run.to_str().ok_or("invalid compiler run")?.parse()?;
            let attempt = attempt
                .to_str()
                .ok_or("invalid compiler attempt")?
                .parse()?;
            let row = unique_json::decode(io::read_to_string(io::stdin().lock())?.as_bytes())?;
            let temp = std::env::var_os("RUNNER_TEMP").ok_or("missing RUNNER_TEMP")?;
            let reads = report_pin::runtime::Publisher::new(Path::new(&temp))?;
            report_parents::runtime::verify_backfill(&reads, source, run, attempt, &row)?;
            reads.finish()?;
            Ok(Value::Null)
        }
        [command, ..] if command == "verify-report-parent" => Err(
            "usage: trureturing-compiler-publication verify-report-parent SOURCE RUN ATTEMPT"
                .into(),
        ),
        [command, source] if command == "follow-compiler-plan" => {
            Ok(report_follow::runtime::follow(source, io::stdin().lock())?)
        }
        [command, source] if command == "compiler-published" => {
            Ok(report_follow::runtime::published(source)?)
        }
        _ => Err(publication_io::USAGE.into()),
    }
}

#[cfg(not(verus_keep_ghost))]
fn main() -> ExitCode {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    if let Some(code) = report_command::runtime::dispatch(&args) {
        return code;
    }
    if let [command, source] = args.as_slice() {
        if command == "pin-report-phase" {
            return report_pin::runtime::run(source);
        }
        if command == "require-compiler-release" {
            return report_publication::runtime::run(report_publication::Check::Compiler, source);
        }
        if command == "confirm-report" {
            return report_publication::runtime::run(report_publication::Check::Report, source);
        }
    }
    if matches!(args.as_slice(), [cmd] if cmd == "pin-compiler") {
        return compiler_pin::runtime::run();
    }
    if matches!(args.first(), Some(cmd) if cmd == "layer-action") {
        return layer::runtime::run(&args[1..]);
    }
    if args
        .first()
        .is_some_and(|command| command == "compiler-progress")
    {
        return progress::runtime::run(&args[1..]);
    }
    if matches!(args.first(), Some(cmd) if cmd=="run-compiler-units") {
        return assigned_units::runtime::assignment_command(&args[1..]);
    }
    if matches!(args.as_slice(),[cmd,_] if cmd=="compiler-receipt-scopes") {
        return compiler_pending::runtime::scope_command(&args[1]);
    }
    if matches!(args.as_slice(),[cmd,_] if cmd=="check-compiler-schedule") {
        return compiler_pending::runtime::schedule_command(&args[1]);
    }
    if matches!(args.as_slice(),[cmd,_] if cmd=="ready-compiler-batches") {
        return compiler_ready::runtime::run(&args[1]);
    }
    if matches!(args.as_slice(), [cmd,_] if cmd=="plan-compiler-dispatch" || cmd=="recover-compiler-dispatch" || cmd=="check-compiler-release")
        || matches!(args.as_slice(), [cmd,_,_] if cmd=="encode-compiler-dispatch")
    {
        return compiler_dispatch::runtime::run(&args);
    }
    if matches!(args.as_slice(), [cmd,_] | [cmd,_,_] if cmd=="compiler-result-artifact") {
        return compiler_jobs::runtime::artifact_command(
            &args[1],
            args.get(2).map(|arg| arg.as_os_str()),
        );
    }
    if matches!(args.as_slice(),[cmd,_] if cmd=="resolve-compiler-dispatch" || cmd=="compiler-job-results")
    {
        return compiler_jobs::runtime::run(&args[1], &args[0]);
    }
    if matches!(args.as_slice(),[cmd,_,_] if cmd=="compose-compiler-matrix") {
        return compiler_matrix::runtime::build(&args[1], &args[2]);
    }
    if matches!(args.as_slice(),[cmd,_,_,_] if cmd=="select-compiler-matrix") {
        return compiler_matrix::runtime::run(&args[1], &args[2], &args[3]);
    }
    if matches!(args.first(),Some(cmd) if cmd=="run-compiler-shard-batch") {
        return compiler_pending::runtime::batch_command(&args[1..]);
    }
    if matches!(args.as_slice(),[cmd,_] if cmd=="check-compiler-results" || cmd=="check-compiler-batch")
    {
        return compiler_receipts::runtime::results_command(
            &args[1],
            args[0] == "check-compiler-batch",
        );
    }
    if matches!(args.as_slice(), [cmd] if cmd == "coordinate-compiler") {
        return compiler_controller::runtime::run();
    }
    if matches!(args.as_slice(), [cmd] if cmd == "prepare-compiler-resume") {
        return compiler_pending::runtime::prepare_command();
    }
    if matches!(args.first(),Some(cmd) if cmd=="compiler-pending-shards") {
        return compiler_pending::runtime::run(&args[1..]);
    }
    if matches!(args.as_slice(),[cmd,_] if cmd=="compiler-receipts") {
        return module_promotion::runtime::receipt_command(&args[1]);
    }
    if matches!(args.as_slice(), [cmd] if cmd == "compiler-source-keys") {
        return compiler_keys::runtime::run();
    }
    if args
        .first()
        .is_some_and(|cmd| cmd == "report-utility-workspace")
    {
        return match utility_workspace::runtime::scoped_workspace(&args[1..]) {
            Ok(v) => {
                println!("{v}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("utility workspace: {e}");
                ExitCode::FAILURE
            }
        };
    }
    if matches!(args.as_slice(), [cmd, _] if cmd == "checkout-report-targets") {
        return compiler_keys::runtime::checkout(&args[1]);
    }
    if matches!(args.as_slice(), [cmd] if cmd == "module-plan-action") {
        return compiler_checkout::runtime::plan_action();
    }
    if matches!(args.as_slice(), [cmd] if cmd == "plan-report-checkout") {
        return report_matrix::runtime::job();
    }
    if matches!(args.as_slice(), [cmd] if cmd == "plan-compiler-checkout") {
        return compiler_checkout::runtime::job();
    }
    if args
        .first()
        .is_some_and(|cmd| cmd == "restore-published-compiler")
    {
        return module_promotion::runtime::restore_published(&args[1..]);
    }
    if matches!(args.as_slice(),[arg] if arg == "replay-compiler-plan") {
        return module_promotion::runtime::replay_compiler_plan();
    }
    if args.first().is_some_and(|arg| arg == "stage-module-index") {
        return module_promotion::runtime::stage(&args[1..]);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "promote-module-index")
    {
        return module_promotion::runtime::run(&args[1..]);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "module-request" || arg == "module-result")
    {
        return module_publication::runtime::run(&args);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "publish-candidate-v4")
    {
        return custom_v4::runtime::run(&args[1..], false, true);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "--candidate-v4-sequence")
    {
        return custom_v4::runtime::run(&args[1..], true, true);
    }
    if args.first().is_some_and(|arg| arg == "publish-custom-v4") {
        return custom_v4::runtime::run(&args[1..], false, false);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "--custom-v4-sequence")
    {
        return custom_v4::runtime::run(&args[1..], true, false);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "public-production-preflight")
    {
        return public_preflight::runtime::run(&args[1..], false);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "--public-preflight-policy")
    {
        return public_preflight::runtime::run(&args[1..], true);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "publish-verified-indexed")
    {
        return write_snapshot::runtime::run(&args[1..], false);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "--verification-write-sequence")
    {
        return write_snapshot::runtime::run(&args[1..], true);
    }
    if args.first().is_some_and(|arg| arg == "select-release-base") {
        return sparse_base::select_packaged(&args[1..]);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "select-sparse-verification")
    {
        return sparse_base::main(&args[1..], true);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "select-verification-base")
    {
        return sparse_base::main(&args[1..], false);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "install-release-base" || arg == "install-sparse-base")
    {
        return sparse_base::install_sparse(&args[1..]);
    }
    if args.first().is_some_and(|arg| arg == "check-sparse-marker") {
        return sparse_base::check_marker(&args[1..]);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "prepare-release-compiler")
    {
        return sparse_base::prepare_release(&args[1..]);
    }
    if args.first().is_some_and(|arg| arg == "prepare-sparse-base") {
        return sparse_base::prepare_sparse(&args[1..]);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "cold-compiler-support")
    {
        return cold_support::runtime::run(&args[1..]);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "open-release-catalog")
    {
        return release_catalog::runtime::run(&args[1..]);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "check-staged-compiler")
    {
        return staged_compiler::runtime::run(&args[1..]);
    }
    finish(run(&args))
}
