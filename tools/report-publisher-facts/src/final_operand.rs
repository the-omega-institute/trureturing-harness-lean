//! Select the final-lane operand from the verified worker installation.
use crate::{publication_policy::equal_bytes, worker_install::Installation};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (operation@ == "finalize-lane".spec_bytes())
))]
fn authorized(operation: &[u8]) -> bool {
    equal_bytes(operation, "finalize-lane".as_bytes())
}

#[cfg_attr(verus_keep_ghost, verus_spec(line => ensures
    line.spec_bytes() == if installation == Installation::Dedicated {
        "native\n".spec_bytes()
    } else {
        "script\n".spec_bytes()
    }
))]
fn select(installation: Installation) -> &'static str {
    match installation {
        Installation::Dedicated => "native\n",
        Installation::LegacyPair | Installation::LegacySingle => "script\n",
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn run() -> Result<(), Box<dyn std::error::Error>> {
    use std::{
        env,
        io::{self, Write},
        path::Path,
    };

    let operation = env::var_os("INPUT_OPERATION").unwrap_or_default();
    if !authorized(operation.as_encoded_bytes()) {
        return Err("final Report operands require finalize-lane".into());
    }
    let runtime = env::var_os("TRURETURING_REPORT_WORKER_RUNTIME")
        .ok_or("missing TRURETURING_REPORT_WORKER_RUNTIME")?;
    let installation = crate::worker_install::observe(Path::new(&runtime))?;
    io::stdout()
        .lock()
        .write_all(select(installation).as_bytes())?;
    Ok(())
}
