#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

// Build the publisher's handlers directly. No generic launcher or worker workspace.
#[path = "../../compiled-judge-runtime/src/archives.rs"]
mod archives;
#[path = "../../../compiler-cache/src/asset_policy.rs"]
mod asset_policy;
mod assignment;
mod availability;
mod bindings;
#[path = "../../compiled-judge-runtime/src/byte_match.rs"]
mod byte_match;
mod cache;
mod catalog;
#[path = "../../../compiler-cache/src/catalog_rate.rs"]
mod catalog_rate;
#[allow(dead_code)]
#[path = "../../../compiler-cache/src/catalog_transport.rs"]
mod catalog_transport;
mod checkout;
#[path = "../../compiled-judge-runtime/src/lake/guard.rs"]
mod checkout_guard;
mod checkout_request;
mod child;
#[path = "../../compiled-judge-runtime/src/child_group.rs"]
mod child_group;
#[path = "../../../compiler-cache/src/compiler_install.rs"]
mod compiler_install;
#[path = "../../../compiler-cache/src/compiler_paths.rs"]
mod compiler_paths;
#[path = "../../compiled-judge-runtime/src/report_publish.rs"]
mod report_publish;
// The compiler also consumes these modules for its own submission and restore commands.
#[allow(dead_code, unused_imports)]
#[path = "../../../compiler-cache/src/compiler_receipts.rs"]
mod compiler_receipts;
mod compiler_session;
#[allow(dead_code)]
#[path = "../../../compiler-cache/src/compiler_transport.rs"]
mod compiler_transport;
#[path = "../../compiled-judge-runtime/src/composition.rs"]
mod composition;
mod coordinator;
mod coordinator_inputs;
#[cfg(any(test, verus_keep_ghost))]
mod coordinator_inputs_tests;
mod coordinator_io;
mod coordinator_wave;
mod deployment;
mod discovery;
mod dispatch;
mod dispatch_read;
mod final_operand;
mod final_report;
#[path = "../../compiled-judge-runtime/src/frontier.rs"]
mod frontier;
mod handoff;
#[path = "../../compiled-judge-runtime/src/inputs.rs"]
mod inputs;
#[path = "../../compiled-judge-runtime/src/inspector_directory.rs"]
mod inspector_directory;
#[path = "../../compiled-judge-runtime/src/inspector_material.rs"]
mod inspector_material;
#[path = "../../compiled-judge-runtime/src/inspector_origin.rs"]
mod inspector_origin;
#[path = "../../compiled-judge-runtime/src/inspector_rows.rs"]
mod inspector_rows;
#[path = "../../../compiler-cache/src/interface_binding.rs"]
mod interface_binding;
#[path = "../../compiled-judge-runtime/src/lane_distribution.rs"]
mod lane_distribution;
mod layout_check;
mod observation;
#[allow(dead_code, unused_imports)]
#[path = "../../../compiler-cache/src/observer_io.rs"]
mod observer_io;
mod owner_layout;
mod paired;
mod publish_operand;
#[allow(dead_code)]
#[path = "../../../compiler-cache/src/receipt_selection.rs"]
mod receipt_selection;
mod report_action;
mod report_submit;
mod session_control;
mod session_reader;
mod stage;
mod supervisor;
// The compiler also uses the subprocess helpers in this shared budget module.
#[allow(dead_code)]
#[path = "../../../compiler-cache/src/operation_budget.rs"]
mod operation_budget;
#[cfg(verus_keep_ghost)]
mod package;
// The shared policy also defines workspace-only routes.
#[path = "../../shared/gzip.rs"]
mod gzip;
#[allow(dead_code)]
#[path = "../../compiled-judge-runtime/src/policy.rs"]
mod policy;
mod poll;
#[path = "../../compiled-judge-runtime/src/prebuilt.rs"]
mod prebuilt;
#[allow(dead_code, unused_imports)]
#[path = "../../../compiler-cache/src/publication_bytes.rs"]
mod publication_bytes;
#[allow(dead_code, unused_imports)]
#[path = "../../../compiler-cache/src/publication_policy.rs"]
mod publication_policy;
#[cfg(verus_keep_ghost)]
#[path = "../tests/publisher.rs"]
mod publisher_tests;
mod report_cache;
#[path = "../../compiled-judge-runtime/src/report_inventory.rs"]
mod report_inventory;
#[path = "../../../compiler-cache/src/report_pair.rs"]
mod report_pair;
#[path = "../../compiled-judge-runtime/src/report_ready.rs"]
mod report_ready;
#[path = "../../compiled-judge-runtime/src/report_shard.rs"]
mod report_shard;
#[path = "../../compiled-judge-runtime/src/report_source.rs"]
mod report_source;
#[path = "../../compiled-judge-runtime/src/report_trace.rs"]
mod report_trace;
#[path = "../../shared/scoped_install.rs"]
mod scoped_install;
mod selection;
#[path = "../../../compiler-cache/src/unique_json.rs"]
mod unique_json;
mod units;
mod wave;
mod wave_inputs;
mod worker_install;
#[allow(dead_code, unused_imports)]
#[path = "../../compiled-judge-runtime/src/workspace.rs"]
mod workspace;

// The shared activation code never inherits another installer's inventory.
#[cfg(not(verus_keep_ghost))]
const CLEAR_CACHE_ENV: [&str; 3] = [
    "TRURETURING_CACHE_RUNTIME_HOST",
    "TRURETURING_CACHE_RUNTIME_FILES",
    "TRURETURING_CACHE_RUNTIME_PACKAGE",
];

// The original Report distribution has no program digest in its provenance.
#[cfg(not(verus_keep_ghost))]
const LEGACY_LAUNCHERS: [&str; 3] = [
    "741e2ad8fd3d34b0583bec86803bce54f0092ebc0e0d457f01f0a93d7c042d6a",
    "4ada3a5278b35ab0ba02296376f0b6c177696024efe4d6b05219063215fb91d5",
    "f0f93cc0be2f15507a3ed21254e4e82ae68b15467fcf305a711d05615f56aa7c",
];

#[cfg(not(verus_keep_ghost))]
fn compiler_availability() -> Result<(), Box<dyn std::error::Error>> {
    use serde_json::Value;
    use std::io::{self, Read, Write};
    let mut input = Vec::new();
    io::stdin().read_to_end(&mut input)?;
    let Value::Array(request) = unique_json::decode(&input)? else {
        return Err("expected a compiler availability request".into());
    };
    let Ok([operation, first, second, third, fourth, fifth]) = <[Value; 6]>::try_from(request)
    else {
        return Err("expected five compiler availability operands".into());
    };
    let result = match operation.as_str() {
        Some("current") => availability::current(first, second, third, fourth, fifth)?,
        Some("paired") => paired::paired(first, second, third, fourth, fifth)?,
        _ => return Err("unknown compiler availability operation".into()),
    };
    let mut out = io::stdout().lock();
    serde_json::to_writer(&mut out, &result)?;
    writeln!(out)?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    use std::env;
    use std::os::unix::ffi::OsStrExt;
    use std::process::ExitCode;
    #[derive(Clone, Copy)]
    enum Entry {
        Help,
        Version,
        Cache,
        Run(fn() -> Result<(), Box<dyn std::error::Error>>),
    }
    let entries: [(&[u8], Entry); _] = [
        (b"--help", Entry::Help),
        (b"--version", Entry::Version),
        (b"report-publisher-bindings", Entry::Run(bindings::run)),
        (b"report-cache", Entry::Cache),
        (b"report-cache-batch", Entry::Run(report_cache::batch)),
        (b"report-read-catalog", Entry::Run(report_cache::catalogs)),
        (b"report-resolve-catalog", Entry::Run(report_cache::resolve)),
        (
            b"report-restore-units",
            Entry::Run(report_cache::restore_units),
        ),
        (b"report-restore-base", Entry::Run(final_report::run)),
        (b"report-action", Entry::Run(report_action::run)),
        (b"report-seed", Entry::Run(report_cache::seed::run)),
        (b"report-backfill", Entry::Run(report_cache::backfill::run)),
        (b"report-restore", Entry::Run(report_cache::restore::run)),
        (
            b"report-restore-compilers",
            Entry::Run(report_cache::restore::compilers::run),
        ),
        (b"report-restore-pr", Entry::Run(report_cache::restore::pr)),
        (b"report-coordinate", Entry::Run(coordinator::run)),
        (b"report-reuse", Entry::Run(report_cache::reuse::run)),
        (b"report-publish", Entry::Run(report_cache::publish::run)),
        (b"report-final-operand", Entry::Run(final_operand::run)),
        (b"report-publish-operand", Entry::Run(publish_operand::run)),
        (b"report-final-lane", Entry::Run(final_report::publish)),
        (b"report-save-units", Entry::Run(report_cache::save_units)),
        (b"report-publish-catalog", Entry::Run(report_cache::publish)),
        (
            b"report-compiler-inventory",
            Entry::Run(report_cache::inventory),
        ),
        (b"report-dispatch-batch", Entry::Run(handoff::run)),
        (b"report-checkout", Entry::Run(checkout_request::run)),
        (
            b"report-compiler-availability",
            Entry::Run(compiler_availability),
        ),
        (
            b"report-inherited-compilers",
            Entry::Run(report_cache::warm_session::run),
        ),
        (b"report-compiler-session", Entry::Run(session_control::run)),
        (b"report-owner-layout", Entry::Run(owner_layout::run)),
        (b"report-ensure-owners", Entry::Run(owner_layout::publish)),
        (
            b"report-cache-listing",
            Entry::Run(report_cache::listing_session::run),
        ),
        (b"report-poll-workers", Entry::Run(poll::run)),
        (
            b"report-wave-evidence",
            Entry::Run(report_cache::evidence::run),
        ),
        (b"report-prepare-wave", Entry::Run(wave::run)),
        (b"report-select-units", Entry::Run(units::run)),
        (b"report-merge-catalog", Entry::Run(catalog::run)),
        (b"report-discover-units", Entry::Run(discovery::run)),
        (b"report-assignment-name", Entry::Run(assignment::run)),
        (b"report-verify-worker", Entry::Run(dispatch::run)),
        (b"report-deployment", Entry::Run(deployment::run)),
        (b"report-observation-retry", Entry::Run(observation::run)),
        (b"report-fact-inputs", Entry::Run(inputs::run)),
        (b"report-assigned-facts", Entry::Run(inputs::assigned)),
        (b"report-frontiers", Entry::Run(frontier::run)),
        (b"report-compose-facts", Entry::Run(composition::run)),
        (b"report-archive-checks", Entry::Run(archives::run)),
    ];
    let usage = "Usage: trureturing-compiled-judge-runtime REPORT_COMMAND";
    let args: Vec<_> = env::args_os().skip(1).collect();
    let bytes: Vec<_> = args.iter().map(|s| s.as_bytes()).collect();
    // Accept only the fixed worker and Action argument vectors.
    let command = match bytes.as_slice() {
        [b"report-publish", tail @ ..] if report_publish::work(tail) => &bytes[..1],
        [b"report-publish", ..] => &bytes[..0],
        [b"report-seed", b"--plan", _, b"--lane", _]
        | [b"report-backfill", b"--source", _]
        | [b"report-restore" | b"report-restore-compilers" | b"report-restore-pr", _] => {
            &bytes[..1]
        }
        [b"report-seed"
        | b"report-backfill"
        | b"report-restore"
        | b"report-restore-compilers"
        | b"report-restore-pr", ..] => &bytes[..0],
        other => other,
    };
    let Some(i) = selection::command(command, &entries.map(|(name, _)| name)) else {
        eprintln!("{usage}");
        return ExitCode::from(2);
    };
    match entries[i].1 {
        Entry::Help => {
            println!("{usage}");
            print!("JSON commands:");
            for (verb, entry) in entries {
                if matches!(entry, Entry::Run(_) | Entry::Cache) {
                    print!(" {}", std::str::from_utf8(verb).unwrap());
                }
            }
            println!(" report-shard report-conflicts report-traces report-early-groups report-fingerprint report-source report-install report-row report-unit-row report-unit-writes report-backfill-units report-publication report-dispatch report-workers report-worker-owner report-wave report-lanes report-owner-lanes report-paired-shard report-prebuilt-misses report-repair-missing report-repair-members report-ready-wave report-address-page report-group-reads report-plan-job report-plan-source report-session report-phase report-writer report-plan-artifact report-hash-stream report-index report-owners report-projections");
        }
        Entry::Version => println!(
            "trureturing-compiled-judge-runtime {}",
            env!("CARGO_PKG_VERSION")
        ),
        Entry::Cache => return report_cache::run(),
        Entry::Run(run) => {
            if let Err(error) = run() {
                if args[0] == "report-action" {
                    let message: String = error
                        .to_string()
                        .chars()
                        .take_while(|&c| c != '?')
                        .take(220)
                        .collect();
                    eprintln!("Report cache operation failed: {message}");
                } else {
                    eprintln!("{}: {error}", args[0].to_string_lossy());
                }
                return ExitCode::FAILURE;
            }
        }
    }
    ExitCode::SUCCESS
}
