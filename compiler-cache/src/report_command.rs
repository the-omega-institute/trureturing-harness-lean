//! The six Report calls shared by the worker and its direct readers.
//! Inspector owns its argument errors. In particular, materials inspects
//! stdin before accepting a spool. Unrelated calls stay with the publisher.
use crate::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

enum Route {
    Prepare,
    Batch,
    Materials,
    Members,
    Pack,
    Receipts,
    Other,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    (r is Prepare) == (name@ == "inspector-prepare".spec_bytes()),
    (r is Batch) == (name@ == "inspector-batch".spec_bytes()),
    (r is Materials) == (name@ == "inspector-materials-stream".spec_bytes()),
    (r is Members) == (count == 0 && name@ == "report-facet-members".spec_bytes()),
    (r is Pack) == (count == 0 && name@ == "pack-report-shard".spec_bytes()),
    (r is Receipts) == (count == 0 && name@ == "report-observed-receipts".spec_bytes()),
))]
fn select(name: &[u8], count: usize) -> Route {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_strlit("inspector-prepare");
        vstd::string::is_ascii_spec_bytes("inspector-prepare");
        reveal_strlit("inspector-batch");
        vstd::string::is_ascii_spec_bytes("inspector-batch");
        reveal_strlit("inspector-materials-stream");
        vstd::string::is_ascii_spec_bytes("inspector-materials-stream");
        reveal_strlit("report-facet-members");
        vstd::string::is_ascii_spec_bytes("report-facet-members");
        reveal_strlit("pack-report-shard");
        vstd::string::is_ascii_spec_bytes("pack-report-shard");
        reveal_strlit("report-observed-receipts");
        vstd::string::is_ascii_spec_bytes("report-observed-receipts");
        // These two commands have the same byte length.
        assert("inspector-prepare".spec_bytes()[0] != "pack-report-shard".spec_bytes()[0]);
    }
    if equal_bytes(name, "inspector-prepare".as_bytes()) {
        Route::Prepare
    } else if equal_bytes(name, "inspector-batch".as_bytes()) {
        Route::Batch
    } else if equal_bytes(name, "inspector-materials-stream".as_bytes()) {
        Route::Materials
    } else if count != 0 {
        Route::Other
    } else if equal_bytes(name, "report-facet-members".as_bytes()) {
        Route::Members
    } else if equal_bytes(name, "pack-report-shard".as_bytes()) {
        Route::Pack
    } else if equal_bytes(name, "report-observed-receipts".as_bytes()) {
        Route::Receipts
    } else {
        Route::Other
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    match result {
        Ok(value) => args.len() == 1 && *value == args@[0],
        Err(count) => count == args.len() && count != 1,
    },
))]
pub(crate) fn single<T>(args: &[T]) -> Result<&T, usize> {
    if args.len() == 1 {
        Ok(&args[0])
    } else {
        Err(args.len())
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{Route, select};
    use crate::{
        Result, finish, inspector_batch, inspector_materials, observer_io, receipt_selection,
        report_shard_pack, request, unsupported,
    };
    use serde_json::Value;
    use std::{ffi::OsString, io, process::ExitCode};

    pub(crate) fn operand<'a>(
        args: &'a [OsString],
        function: &str,
        parameter: &str,
    ) -> std::result::Result<&'a OsString, String> {
        super::single(args).map_err(|count| {
            if count == 0 {
                format!("{function}() missing 1 required positional argument: '{parameter}'")
            } else {
                format!("{function}() takes 1 positional argument but {count} were given")
            }
        })
    }

    use crate::{
        inspector_child::{optional, phase_with},
        inspector_prepare::{
            producer_path,
            runtime::{UtilityInput, check_producer, publish, restrict, supplied},
        },
        observer_io::io_message,
        report_selection::runtime::inspector_inputs,
        utility_workspace::runtime::workspace,
    };
    use std::path::Path;

    fn prepare(
        args: &[OsString],
        log: Option<&Path>,
    ) -> std::result::Result<(), Box<dyn std::error::Error>> {
        // Only a guarded prebuilt invocation supplies these operands. Never
        // narrow the ordinary worker based on inherited environment values.
        let (root, scoped) = match args {
            [root, mode, scope, utilities] if mode == "--scoped" => {
                (root, Some((Path::new(scope), Path::new(utilities))))
            }
            _ => (operand(args, "prepare", "root")?, None),
        };
        let root = Path::new(root);
        std::env::set_current_dir(root).map_err(|e| io_message(&e, root))?;
        let inputs = phase_with(log, "native-input-selection", "", || {
            let mut inputs = inspector_inputs()?;
            if let Some((scope, _)) = scoped {
                restrict(&mut inputs.modules, scope)?;
            }
            Ok(inputs)
        })?;
        let producer = optional("STRATALINT_LEAN_PRODUCER_DLL");
        if let Some(path) = &producer {
            if !producer_path(path.is_absolute(), path.is_file()) {
                return Err("candidate Lean producer must be an existing absolute path".into());
            }
        }
        let snapshot = phase_with(log, "native-utility-input", "", || {
            if let Some((_, utilities)) = scoped {
                return supplied(utilities).map(UtilityInput::Scoped);
            }
            if let Some(path) = producer {
                check_producer(&path)?;
            }
            workspace(&[]).map(UtilityInput::Workspace)
        })?;
        phase_with(log, "native-input-files", "", || {
            publish(inputs.modules, inputs.configs, snapshot, || false)
        })
    }

    fn inspector_prepare(args: &[OsString]) -> ExitCode {
        // Keep the caller's log location even after entering the workspace.
        let path =
            optional("STRATALINT_INSPECTOR_PHASES").map(|p| std::path::absolute(&p).unwrap_or(p));
        let log = path.as_deref();
        match phase_with(log, "native-prepare", "", || {
            phase_with(log, "native-inputs", "", || prepare(args, log))
        }) {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("lean-inspector-native: {e}");
                ExitCode::FAILURE
            }
        }
    }

    fn observed() -> Result<Value> {
        let (units, entries, physical) = request()?;
        let rows = receipt_selection::runtime::observed(units, entries, physical)?;
        receipt_selection::observed_response(rows).or_else(unsupported)
    }

    pub(crate) fn dispatch(args: &[OsString]) -> Option<ExitCode> {
        let (command, rest) = args.split_first()?;
        Some(match select(command.as_encoded_bytes(), rest.len()) {
            Route::Prepare => inspector_prepare(rest),
            Route::Batch => inspector_batch::runtime::run(rest),
            Route::Materials => inspector_materials::runtime::run(rest),
            Route::Members => {
                match observer_io::lake_members(io::stdin().lock(), io::stdout().lock()) {
                    Ok(()) => ExitCode::SUCCESS,
                    Err(error) => {
                        eprintln!("{error}");
                        ExitCode::FAILURE
                    }
                }
            }
            Route::Pack => {
                finish(request().and_then(|req| Ok(report_shard_pack::runtime::command(req)?)))
            }
            Route::Receipts => finish(observed()),
            Route::Other => return None,
        })
    }
}
