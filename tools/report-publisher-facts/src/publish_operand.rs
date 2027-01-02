//! Select a single ordinary launch protocol before the worker takes its lock.
use crate::{publication_policy::equal_bytes, worker_install::Installation};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(not(verus_keep_ghost), derive(Debug, Eq, PartialEq))]
#[derive(Clone, Copy)]
pub(crate) enum Protocol {
    Script,
    ScriptWithExtract,
    Native,
}

// The dedicated packages before #1305 and #1305 itself return two exact
// usage diagnostics for an unknown option. A failed capability probe is
// otherwise ambiguous. In particular, never accept a partial stdout line.
macro_rules! older_usage { () => { "Usage: trureturing-report-worker --host-root HOST (prepare-dependencies FULL_BUILD=1 | report-worker prepare | report-worker run SCRIPT [ARGS...])\n" } }
macro_rules! extract_usage { () => { "Usage: trureturing-report-worker --host-root HOST (prepare-dependencies FULL_BUILD=1 | report-worker prepare | report-worker extract | report-worker run SCRIPT [ARGS...])\n" } }

#[cfg_attr(verus_keep_ghost, verus_spec(p => ensures
    (p == Some(Protocol::Native)) <==> (code == Some(0i32)
        && out@ == "report-publish-v1\n".spec_bytes() && err.len() == 0),
    (p == Some(Protocol::Script)) <==> (code == Some(2i32) && out.len() == 0 && err@ == older_usage!().spec_bytes()),
    (p == Some(Protocol::ScriptWithExtract)) <==> (code == Some(2i32) && out.len() == 0 && err@ == extract_usage!().spec_bytes()),
))]
fn response(code: Option<i32>, out: &[u8], err: &[u8]) -> Option<Protocol> {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_strlit(older_usage!());
        reveal_strlit(extract_usage!());
        vstd::string::is_ascii_spec_bytes(older_usage!());
        vstd::string::is_ascii_spec_bytes(extract_usage!());
        assert(older_usage!().spec_bytes().len() != extract_usage!().spec_bytes().len());
    }
    if code == Some(0) && equal_bytes(out, "report-publish-v1\n".as_bytes()) && err.is_empty() {
        return Some(Protocol::Native);
    }
    if code == Some(2) && out.is_empty() {
        if equal_bytes(err, older_usage!().as_bytes()) {
            return Some(Protocol::Script);
        }
        if equal_bytes(err, extract_usage!().as_bytes()) {
            return Some(Protocol::ScriptWithExtract);
        }
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(p => ensures
    installation == Installation::Dedicated ==> p == probe,
    installation != Installation::Dedicated ==> p == Some(Protocol::Script),
    p == Some(Protocol::Native) ==> installation == Installation::Dedicated && probe == Some(Protocol::Native),
))]
fn select(installation: Installation, probe: Option<Protocol>) -> Option<Protocol> {
    match installation {
        Installation::Dedicated => probe,
        Installation::LegacyPair | Installation::LegacySingle => Some(Protocol::Script),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result.spec_bytes() == "native\n".spec_bytes()) == (protocol == Protocol::Native),
    (result.spec_bytes() == "script\n".spec_bytes()) == (protocol != Protocol::Native),
))]
fn operand(protocol: Protocol) -> &'static str {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_strlit("native\n");
        reveal_strlit("script\n");
        vstd::string::is_ascii_spec_bytes("native\n");
        vstd::string::is_ascii_spec_bytes("script\n");
        assert("native\n".spec_bytes()[0] != "script\n".spec_bytes()[0]);
        assert("native\n".spec_bytes() != "script\n".spec_bytes());
    }
    match protocol {
        Protocol::Native => "native\n",
        Protocol::ScriptWithExtract | Protocol::Script => "script\n",
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn protocol(runtime: &std::path::Path) -> Result<Protocol, Box<dyn std::error::Error>> {
    use std::process::{Command, Stdio};
    let installation = crate::worker_install::observe(runtime)?;
    let probe = if installation == Installation::Dedicated {
        // No host path, credential or inherited stdin is needed to query a
        // dedicated worker. The query cannot select a Report entry point.
        let reply = Command::new(runtime)
            .env_clear()
            .arg("--report-publish-protocol")
            .stdin(Stdio::null())
            .output()?;
        response(reply.status.code(), &reply.stdout, &reply.stderr)
    } else {
        None
    };
    select(installation, probe).ok_or_else(|| "unknown ordinary Report launch protocol".into())
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn run() -> Result<(), Box<dyn std::error::Error>> {
    use std::{
        env,
        io::{self, Write},
        path::Path,
    };
    if env::var_os("INPUT_OPERATION").as_deref() != Some(std::ffi::OsStr::new("publish")) {
        return Err("ordinary Report operands require publish".into());
    }
    let runtime = env::var_os("TRURETURING_REPORT_WORKER_RUNTIME")
        .ok_or("missing TRURETURING_REPORT_WORKER_RUNTIME")?;
    io::stdout()
        .lock()
        .write_all(operand(protocol(Path::new(&runtime))?).as_bytes())?;
    Ok(())
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;
    #[test]
    fn only_exact_dedicated_responses_enable_native_publication() {
        let native = b"report-publish-v1\n";
        for code in [None, Some(1), Some(2), Some(126)] {
            assert_eq!(response(code, native, b""), None);
        }
        for bad in [
            b"report-publish-v1".as_slice(),
            b"report-publish-v1\r\n",
            b"report-publish-v1\nscript\n",
            b"",
        ] {
            assert_eq!(response(Some(0), bad, b""), None);
        }
        assert_eq!(response(Some(0), native, b"warning"), None);
        assert_eq!(response(Some(2), b"", b"usage"), None);
        assert_eq!(response(Some(2), b"x", older_usage!().as_bytes()), None);
        assert_eq!(response(Some(1), b"", extract_usage!().as_bytes()), None);
        assert_eq!(
            response(Some(2), b"", extract_usage!().as_bytes()),
            Some(Protocol::ScriptWithExtract)
        );
        assert_eq!(
            response(Some(2), b"", older_usage!().as_bytes()),
            Some(Protocol::Script)
        );
        let reply = response(Some(0), native, b"");
        assert_eq!(
            select(Installation::Dedicated, reply),
            Some(Protocol::Native)
        );
        assert_eq!(select(Installation::Dedicated, None), None);
        for kind in [Installation::LegacyPair, Installation::LegacySingle] {
            assert_eq!(select(kind, reply), Some(Protocol::Script));
        }
    }
}
