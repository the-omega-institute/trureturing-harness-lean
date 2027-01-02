//! Route the owner-pinned Report action. Only a protected writer can
//! request an assignment verifier, select a worker, or reach publication.
use crate::bindings::Operation;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[derive(Clone, Copy)]
enum Route {
    Compilers,
    Push,
    Pull,
    Writer(Operation),
}

enum Decision {
    Allow,
    WrongEvent,
    MissingInput,
    Denied,
    MissingWorker,
    MissingOwner,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Allow) == match route {
        Route::Compilers => input,
        Route::Push => !pr && input,
        Route::Pull => pr && input,
        Route::Writer(op) => protected && !pr
            && ((op == Operation::Publish || op == Operation::Reuse) ==> worker && owner)
            && (op == Operation::Finalize ==> worker),
    },
))]
fn authorize(
    route: Route,
    pr: bool,
    protected: bool,
    input: bool,
    worker: bool,
    owner: bool,
) -> Decision {
    match route {
        Route::Push if pr => Decision::WrongEvent,
        Route::Pull if !pr => Decision::WrongEvent,
        Route::Compilers | Route::Pull | Route::Push => {
            if input {
                Decision::Allow
            } else {
                Decision::MissingInput
            }
        }
        Route::Writer(op) => {
            let owned = matches!(op, Operation::Publish | Operation::Reuse);
            if !protected || pr {
                Decision::Denied
            } else if !worker && (owned || matches!(op, Operation::Finalize)) {
                Decision::MissingWorker
            } else if !owner && owned {
                Decision::MissingOwner
            } else {
                Decision::Allow
            }
        }
    }
}

// A worker receives exactly one operand. Invalid probes never select a script.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Some(true)) == (reply@ == "native\n".spec_bytes()),
    (result == Some(false)) == (reply@ == "script\n".spec_bytes()),
))]
fn native_operand(reply: &[u8]) -> Option<bool> {
    use crate::publication_policy::equal_bytes;
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_strlit("native\n");
        reveal_strlit("script\n");
        vstd::string::is_ascii_spec_bytes("native\n");
        vstd::string::is_ascii_spec_bytes("script\n");
        assert("native\n".spec_bytes()[0] != "script\n".spec_bytes()[0]);
    }
    if equal_bytes(reply, "native\n".as_bytes()) {
        Some(true)
    } else if equal_bytes(reply, "script\n".as_bytes()) {
        Some(false)
    } else {
        None
    }
}

mod command;
#[cfg(not(verus_keep_ghost))]
pub(crate) use command::run;
#[cfg(any(test, verus_keep_ghost))]
mod tests;
