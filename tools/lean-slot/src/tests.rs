#![cfg(all(test, not(verus_keep_ghost)))]

use super::*;
use std::os::unix::ffi::OsStringExt;

fn original() -> Vec<OsString> {
    [
        "--role",
        "lean-producer",
        "--lean-slot",
        "--",
        "worker",
        "--lean-slot",
    ]
    .map(OsString::from)
    .to_vec()
}

#[test]
fn canonical_invocation_preserves_worker_arguments() {
    let mut args = original();
    args.push(OsString::from_vec(vec![0xff]));
    assert_eq!(capacity(&args, |_| None), Some(5));
    let child = supervisor(OsStr::new("./report-supervisor.sh"), &args, true);
    let expected: Vec<_> = [&args[..2], &args[3..]].concat();
    assert!(child.get_args().eq(&expected));
    let legacy = supervisor(OsStr::new("./report-supervisor.sh"), &args, false);
    assert!(legacy.get_args().eq(&args));
}

#[test]
fn legacy_owns_invalid_and_noncanonical_options() {
    let mut args = original();
    for role in ["-lean", "Lean", "lean producer", ""] {
        args[1] = role.into();
        assert_eq!(capacity(&args, |_| None), None);
    }
    args[1] = "lean-producer".into();
    assert_eq!(capacity(&args[..4], |_| None), None);
    args.swap(2, 3);
    assert_eq!(capacity(&args, |_| None), None);
    assert_eq!(capacity(&["--role".into()], |_| None), None);
}

#[test]
fn legacy_owns_special_public_environment_inputs() {
    for (key, value) in [
        ("STRATALINT_SUPERVISOR_CLOCK", "/clock"),
        ("STRATALINT_SUPERVISOR_CLOCK", "bad-clock"),
        ("PREFLIGHT_DEADLINE_AT", "00000000000"),
        ("PREFLIGHT_DEADLINE_AT", "broken"),
        ("STRATALINT_LEAN_MAX_CONCURRENCY", "65"),
        ("STRATALINT_LEAN_MAX_CONCURRENCY", "01"),
        ("STRATALINT_LOCK_TIMEOUT_SECONDS", "0"),
        ("STRATALINT_LOCK_TIMEOUT_SECONDS", "86401"),
        ("STRATALINT_BUILD_TIMEOUT_SECONDS", "08"),
        ("STRATALINT_BUILD_TIMEOUT_SECONDS", "86401"),
    ] {
        assert_eq!(
            capacity(&original(), |name| (name == key).then(|| value.into())),
            None
        );
    }
    assert_eq!(
        capacity(&original(), |name| {
            (name == "STRATALINT_LEAN_MAX_CONCURRENCY").then(|| "64".into())
        }),
        Some(64)
    );
    assert_eq!(
        capacity(&original(), |name| {
            (name == "STRATALINT_BUILD_TIMEOUT_SECONDS").then(|| "0".into())
        }),
        Some(5)
    );
}

#[test]
fn owned_process_completion_preserves_status() {
    const MODE: &str = "TRURETURING_LEAN_SLOT_TEST_PROCESS";
    const TEST: &str = "tests::owned_process_completion_preserves_status";
    let invoke = |mode| {
        let mut child = Command::new(env::current_exe().unwrap());
        child.args(["--exact", TEST]).env(MODE, mode);
        child.stdout(std::process::Stdio::null());
        child
    };
    match env::var(MODE).as_deref() {
        Ok("mock") => std::process::exit(37),
        Ok("waiter") => {
            let status = process::Signals::block()
                .unwrap()
                .run(invoke("mock"))
                .unwrap();
            std::process::exit(status);
        }
        _ => {
            let mut waiter = invoke("waiter");
            // The test harness creates extra threads. Block before exec so
            // they inherit the mask of the single-threaded production waiter.
            unsafe {
                waiter.pre_exec(|| process::Signals::block().map(|_| ()));
            }
            assert_eq!(waiter.status().unwrap().code(), Some(37));
        }
    }
}
