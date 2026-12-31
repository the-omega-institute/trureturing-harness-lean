//! Observe one round of the protected Report worker supervisor.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed <==> (publisher && crate::assignment::source_sha(source@)),
))]
pub(crate) fn authorized(publisher: bool, source: &[u8]) -> bool {
    publisher && crate::policy::report_hex(source, 40)
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid <==> (0 < maximum <= 64 && active + pending <= maximum),
))]
fn reservation_capacity(maximum: usize, active: usize, pending: usize) -> bool {
    crate::archives::dispatch_capacity(maximum, active) && pending <= maximum - active
}

// The parser supplies calendar validity. Fixed UTC seconds also preserve
// chronological order when selecting the earliest start as text.
#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid <==> (parsed && text.len() == 20 && text@[10] == 84u8 && text@[19] == 90u8),
))]
fn utc_seconds(text: &[u8], parsed: bool) -> bool {
    parsed && text.len() == 20 && text[10] == 84u8 && text[19] == 90u8
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (id > 0 && !duplicate),
))]
fn fresh_run(id: u64, duplicate: bool) -> bool {
    id > 0 && !duplicate
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires !published ==> read.requires(()),
    ensures
        published ==> result == Ok::<bool, E>(true),
        !published ==> read.ensures((), result),
))]
fn publication<E>(published: bool, read: impl FnOnce() -> Result<bool, E>) -> Result<bool, E> {
    if published {
        Ok(true)
    } else {
        read()
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.is_some() <==> (0 <= nanos < 1_000_000_000 &&
        0 <= seconds * 1_000_000_000 + nanos <= u64::MAX),
    result.is_some() ==> result.unwrap() == seconds * 1_000_000_000 + nanos,
))]
fn clock_nanos(seconds: i64, nanos: i64) -> Option<u64> {
    if nanos < 0 || nanos >= 1_000_000_000 {
        return None;
    }
    let total = seconds as i128 * 1_000_000_000 + nanos as i128;
    if total < 0 || total > u64::MAX as i128 {
        return None;
    }
    Some(total as u64)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{monotonic_ns, run};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{authorized, clock_nanos, publication};
    use crate::{archives, compiler_transport::runtime::Api, report_cache::request, report_submit};
    use serde::Deserialize;
    use serde_json::{json, value::RawValue, Value};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env,
        error::Error,
        io::{self, Read, Write},
        os::unix::process::ExitStatusExt,
        path::{Path, PathBuf},
        process::{Command, Output, Stdio},
    };
    use time::{format_description::well_known::Rfc3339, OffsetDateTime};

    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    type Assignment = (Vec<String>, String);
    type Observation = (u64, String, Option<String>);

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Poll {
        maximum: usize,
        published: bool,
        active: Vec<(u64, Assignment)>,
        pending: BTreeMap<String, Assignment>,
        cooldown: BTreeMap<String, u64>,
    }

    fn decode(stdin: impl Read) -> Result<Option<Poll>> {
        let Some(raw) = serde_json::from_reader::<_, Option<Box<RawValue>>>(stdin)? else {
            return Ok(None);
        };
        if !raw.get().starts_with('{') {
            return Err("expected a Report worker poll object or null".into());
        }
        Ok(Some(serde_json::from_str(raw.get())?))
    }

    fn compiler_published(
        compiler: &Path,
        source: &str,
        mut execute: impl FnMut(&mut Command) -> io::Result<Output>,
    ) -> Result<bool> {
        if !compiler.is_absolute() {
            return Err(
                "Report polling requires an absolute TRURETURING_REPORT_COMPILER path".into(),
            );
        }
        let value = report_submit::read_report(|| {
            let mut command = Command::new(compiler);
            command
                .args(["compiler-published", source])
                .stdin(Stdio::null());
            let output = execute(&mut command)?;
            if !output.status.success() {
                let code = output
                    .status
                    .code()
                    .or_else(|| output.status.signal().map(|signal| -signal))
                    .ok_or("missing compiler publication exit status")?;
                return Err(format!(
                    "compiler-published failed at {source} (exit {code}): {}",
                    String::from_utf8_lossy(&output.stderr).trim(),
                )
                .into());
            }
            serde_json::from_slice(&output.stdout)
                .map_err(|_| "invalid compiler publication response".into())
        })?;
        value
            .as_bool()
            .ok_or_else(|| "invalid compiler publication response".into())
    }

    #[cfg(target_os = "linux")]
    pub(crate) fn monotonic_ns() -> Result<u64> {
        use rustix::time::{clock_gettime, ClockId};

        let clock = clock_gettime(ClockId::Monotonic);
        clock_nanos(clock.tv_sec, clock.tv_nsec.into()).ok_or_else(|| "invalid worker clock".into())
    }

    #[cfg(target_os = "macos")]
    pub(crate) fn monotonic_ns() -> Result<u64> {
        // CLOCK_UPTIME_RAW converts mach_absolute_time to nanoseconds, the
        // clock CPython uses for time.monotonic_ns on Darwin.
        let mut clock = libc::timespec {
            tv_sec: 0,
            tv_nsec: 0,
        };
        // SAFETY: clock is a writable timespec for the duration of the call.
        if unsafe { libc::clock_gettime(libc::CLOCK_UPTIME_RAW, &mut clock) } != 0 {
            return Err(io::Error::last_os_error().into());
        }
        clock_nanos(clock.tv_sec, clock.tv_nsec).ok_or_else(|| "invalid worker clock".into())
    }

    fn poll(
        request: Poll,
        observe: impl FnOnce(&[u64], &[&str], &str) -> Result<Vec<Observation>>,
        read: impl FnOnce() -> Result<bool>,
        clock: impl FnOnce() -> Result<u64>,
    ) -> Result<Value> {
        let Poll {
            maximum,
            published,
            active,
            pending,
            cooldown,
        } = request;
        if !super::reservation_capacity(maximum, active.len(), pending.len()) {
            return Err("invalid reservations".into());
        }
        let mut seen = BTreeSet::new();
        let mut ids = Vec::with_capacity(active.len());
        for &(id, _) in &active {
            if !super::fresh_run(id, !seen.insert(id)) {
                return Err("invalid or repeated Report run ID".into());
            }
            ids.push(id);
        }
        let titles: Vec<_> = pending.keys().map(String::as_str).collect();
        if titles.contains(&"") {
            return Err("empty pending Report worker title".into());
        }
        let mut since = None;
        for (_, start) in active
            .iter()
            .map(|(_, assignment)| assignment)
            .chain(pending.values())
        {
            if !super::utc_seconds(
                start.as_bytes(),
                OffsetDateTime::parse(start, &Rfc3339).is_ok(),
            ) {
                return Err("invalid Report worker start time".into());
            }
            let start = start.as_str();
            since = Some(since.map_or(start, |earliest| std::cmp::min(earliest, start)));
        }
        let rows = match since {
            Some(since) => observe(&ids, &titles, since)?,
            None => Vec::new(),
        };
        let published = publication(published, read)?;
        let now = clock()?;
        let mut state = archives::workers(json!([
            maximum, published, now, active, pending, cooldown, rows
        ]))?;
        state
            .as_object_mut()
            .ok_or("invalid Report worker state")?
            .insert("published".to_owned(), Value::Bool(published));
        Ok(state)
    }

    pub(crate) fn run() -> Result<()> {
        let var = |name: &str| env::var(name).unwrap_or_default();
        let source = env::var("SOURCE")?;
        if !authorized(
            request::publisher(&var, &var("GITHUB_EVENT_NAME")),
            source.as_bytes(),
        ) {
            return Err(
                "Report polling requires the protected report publisher and a valid SOURCE".into(),
            );
        }
        let request = decode(io::stdin().lock())?;
        let mut api = Api::new("the-omega-institute/trureturing");
        let reply = match request {
            None => json!({ "waiting": report_submit::drain(&mut api)? }),
            Some(state) => poll(
                state,
                |active, pending, since| report_submit::observe(&mut api, active, pending, since),
                || {
                    let compiler = PathBuf::from(
                        env::var_os("TRURETURING_REPORT_COMPILER")
                            .ok_or("missing TRURETURING_REPORT_COMPILER")?,
                    );
                    compiler_published(&compiler, &source, |command| {
                        crate::operation_budget::compiler_output(command, &[])
                    })
                },
                monotonic_ns,
            )?,
        };
        let mut line = serde_json::to_vec(&reply)?;
        line.push(b'\n');
        let mut out = io::stdout().lock();
        out.write_all(&line)?;
        out.flush()?;
        Ok(())
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::{cell::RefCell, ffi::OsStr, process::ExitStatus};

        const SOURCE: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        const COMPILER: &str = "/protected/compiler publication";
        const START: &str = "2026-12-31T23:58:00Z";
        const LATER: &str = "2027-01-01T00:00:00Z";
        const TITLE: &str = "Report worker 700/1 current/3/0";
        const EMPTY: &str =
            r#"{"maximum":2,"published":false,"active":[],"pending":{},"cooldown":{}}"#;

        fn empty_poll() -> Poll {
            decode(EMPTY.as_bytes()).unwrap().unwrap()
        }

        #[test]
        fn decodes_one_null_or_object() {
            assert!(decode(&b" null\n"[..]).unwrap().is_none());
            assert_eq!(empty_poll().maximum, 2);
            for input in [
                "",
                "null null",
                "false",
                "[2,false,[],{},{}]",
                "{}",
                r#"{"maximum":2,"published":0,"active":[],"pending":{},"cooldown":{}}"#,
                r#"{"maximum":2,"published":false,"active":[],"pending":{},"cooldown":{},"extra":0}"#,
            ] {
                assert!(decode(input.as_bytes()).is_err(), "{input:?}");
            }
        }

        #[test]
        fn observes_from_the_oldest_start_before_publication_and_clock() -> Result<()> {
            let input = serde_json::from_value(json!({
                "maximum": 3, "published": false,
                "active": [[51, [["D5.A"], LATER]]],
                "pending": {(TITLE): [["D5.B"], START]},
                "cooldown": {"D5.Old": 999},
            }))?;
            let order = RefCell::new(Vec::new());
            let state = poll(
                input,
                |ids, titles, since| {
                    order.borrow_mut().push("observe");
                    assert_eq!(ids, [51]);
                    assert_eq!(titles, [TITLE]);
                    assert_eq!(since, START);
                    Ok(vec![
                        (52, TITLE.into(), None),
                        (51, String::new(), Some("success".into())),
                    ])
                },
                || {
                    order.borrow_mut().push("publication");
                    Ok(true)
                },
                || {
                    order.borrow_mut().push("clock");
                    Ok(1000)
                },
            )?;
            assert_eq!(order.into_inner(), ["observe", "publication", "clock"]);
            assert_eq!(
                state,
                json!({
                    "active": [[52, [["D5.B"], START]]], "pending": {},
                    "cooldown": {"D5.A": 60_000_001_000u64}, "occupied": ["D5.A", "D5.B"],
                    "confirmed": {(TITLE): 52}, "completed": [[51, "success"]],
                    "free": 0, "done": false, "published": true,
                })
            );
            Ok(())
        }

        #[test]
        fn skips_empty_observations_and_preserves_publication() -> Result<()> {
            let state = poll(
                Poll {
                    published: true,
                    ..empty_poll()
                },
                |_, _, _| panic!("unexpected observation"),
                || panic!("unexpected publication read"),
                || Ok(5),
            )?;
            assert_eq!(state["published"], true);
            assert_eq!(state["done"], true);

            let state = poll(
                empty_poll(),
                |_, _, _| panic!("unexpected observation"),
                || Ok(false),
                || Ok(5),
            )?;
            assert_eq!(state["published"], false);
            assert_eq!(state["free"], 2);
            Ok(())
        }

        #[test]
        fn rejects_bad_reservations_before_reads() {
            let assignment = |start: &str| (vec!["D5.A".into()], start.into());
            for (maximum, active) in [
                (0, vec![]),
                (65, vec![]),
                (1, vec![(1, assignment(START)), (2, assignment(START))]),
                (2, vec![(0, assignment(START))]),
                (2, vec![(1, assignment(START)), (1, assignment(START))]),
                (2, vec![(1, assignment("2026-02-30T00:00:00Z"))]),
                (
                    2,
                    vec![(1, assignment("2026-12-31T23:58:00Z&status=queued"))],
                ),
                (2, vec![(1, assignment("2026-12-31T23:58:00+00:00"))]),
            ] {
                let input = Poll {
                    maximum,
                    active,
                    ..empty_poll()
                };
                assert!(poll(
                    input,
                    |_, _, _| panic!("unexpected observation"),
                    || panic!("unexpected publication read"),
                    || panic!("unexpected clock read"),
                )
                .is_err());
            }
        }

        #[test]
        fn failed_observation_stops_before_publication() {
            let mut input = empty_poll();
            input.active.push((51, (vec!["D5.A".into()], START.into())));
            let error = poll(
                input,
                |_, _, _| Err("Report observation failed".into()),
                || panic!("unexpected publication read"),
                || panic!("unexpected clock read"),
            )
            .unwrap_err();
            assert_eq!(error.to_string(), "Report observation failed");
        }

        #[test]
        fn compiler_read_uses_the_pinned_command_and_requires_a_boolean() {
            for (stdout, expected) in [
                ("true\n", Some(true)),
                ("false", Some(false)),
                ("\"false\"", None),
                ("null", None),
                ("true false", None),
            ] {
                let mut calls = 0;
                let result = compiler_published(Path::new(COMPILER), SOURCE, |command| {
                    calls += 1;
                    assert_eq!(command.get_program(), OsStr::new(COMPILER));
                    assert!(command
                        .get_args()
                        .eq([OsStr::new("compiler-published"), OsStr::new(SOURCE)]));
                    Ok(Output {
                        status: ExitStatus::from_raw(0),
                        stdout: stdout.as_bytes().to_vec(),
                        stderr: vec![],
                    })
                });
                assert_eq!(result.ok(), expected, "{stdout:?}");
                assert_eq!(calls, 1);
            }
        }

        #[test]
        fn compiler_read_propagates_process_failure() {
            let error = compiler_published(Path::new(COMPILER), SOURCE, |_| {
                Ok(Output {
                    status: ExitStatus::from_raw(1 << 8),
                    stdout: b"true\n".to_vec(),
                    stderr: b" Resource not accessible by integration (HTTP 403)\n".to_vec(),
                })
            })
            .unwrap_err();
            assert_eq!(error.to_string(), format!(
                "compiler-published failed at {SOURCE} (exit 1): Resource not accessible by integration (HTTP 403)"
            ));
        }

        #[test]
        fn converts_absolute_clock_time_to_nanoseconds() {
            assert_eq!(clock_nanos(24, 123), Some(24_000_000_123));
            assert_eq!(clock_nanos(-1, 0), None);
            assert_eq!(clock_nanos(0, 1_000_000_000), None);
            assert_eq!(clock_nanos(i64::MAX, 0), None);
        }
    }
}
