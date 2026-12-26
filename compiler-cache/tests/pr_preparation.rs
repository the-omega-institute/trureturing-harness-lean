//! Run the publication CLI with only this Rust executable on PATH as git and gh.
#![cfg(not(verus_keep_ghost))]

use rustix::process::{Signal, getpid, getppid, kill_process};
use serde_json::{Value, json};
use std::env;
use std::fs;
use std::io::{Read, Write};
use std::os::fd::OwnedFd;
use std::os::unix::{
    fs::{PermissionsExt, symlink},
    net::{UnixListener, UnixStream},
    process::ExitStatusExt,
};
use std::path::Path;
use std::process::{self, Command, Stdio};
use std::time::{Duration, Instant};

const BASE: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
const HEAD: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
const MERGE: &str = "cccccccccccccccccccccccccccccccccccccccc";
const TARGET: &str = "dddddddddddddddddddddddddddddddddddddddd";
const RUNTIME: &str = "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee";
const REFERENCE: &str = "refs/heads/integration-test";
const WORKFLOW: &str = ".github/workflows/lean-cache-publish.yml";

fn git(args: &[String]) {
    if args == ["check-ref-format", REFERENCE] {
        return;
    }
    assert_eq!(args[..2], ["--no-optional-locks", "-C"]);
    assert_eq!(
        fs::canonicalize(&args[2]).unwrap(),
        env::current_dir().unwrap()
    );
    if args[3..] == ["rev-parse", "HEAD"] {
        println!("{MERGE}");
    } else {
        assert_eq!(args[3..], ["show", "-s", "--format=%P", "HEAD"]);
        println!("{BASE} {HEAD}");
    }
}

fn gh(args: &[String], case: &str) {
    assert_eq!(args.len(), 2);
    assert_eq!(args[0], "api");
    assert_eq!(std::io::stdin().read(&mut [0]).unwrap(), 0);
    let path = args[1].strip_prefix("repos/owner/repo/").unwrap();
    writeln!(
        fs::OpenOptions::new().append(true).open("calls").unwrap(),
        "{path}"
    )
    .unwrap();
    let response = match path {
        "branches/integration-test" => {
            let target = if extended_history(case) { TARGET } else { BASE };
            json!({"protected": true, "commit":{"sha":target}})
        }
        "pulls/12" => json!({
            "number":12, "state": if case=="merged" {"closed"} else {"open"},
            "merged":case=="merged", "head":{"sha":HEAD},
            "labels": if matches!(case,"merged"|"unlabelled") {json!([])} else {json!([{"name":"lean-cache-produce"}])},
            "base":{"ref":"integration-test","repo":{"full_name":"owner/repo"}}
        }),
        "actions/runs/17/attempts/2" => json!({"id":17,"run_attempt":2,"event":"pull_request",
            "head_sha":HEAD,"path":WORKFLOW,"pull_requests":[{"number":99}]}),
        _ if path == format!("commits?sha={TARGET}&per_page=100") => match case {
            "wrong-first" => json!([{"sha":BASE},{"sha":TARGET}]),
            "history" => json!([{"sha":TARGET},{"sha":BASE},{"sha":RUNTIME}]),
            _ => json!([{"sha":TARGET}]),
        },
        _ if path == format!("compare/{BASE}...{TARGET}") => {
            json!({"merge_base_commit":{"sha":if case=="wrong-base" {HEAD} else {BASE}}})
        }
        _ if path == format!("compare/{RUNTIME}...{TARGET}") => {
            json!({"merge_base_commit":{"sha":if case=="wrong-runtime" {HEAD} else {RUNTIME}}})
        }
        _ => panic!("unexpected request {path}"),
    };
    match case {
        "broken" => return print!("{{"),
        "large" => {
            std::io::stderr()
                .write_all(&vec![b'x'; 256 * 1024])
                .unwrap();
            std::io::stdout()
                .write_all(&vec![b' '; 256 * 1024])
                .unwrap();
        }
        _ => {}
    }
    println!("{response}");
    std::io::stdout().flush().unwrap();
    match case {
        "nonzero" => {
            std::io::stderr().write_all(b"  failure \xff\n").unwrap();
            process::exit(7);
        }
        "signal" => kill_process(getpid(), Signal::TERM).unwrap(),
        "cancel" | "interrupt" => {
            let parent = getppid().unwrap();
            assert!(parent.as_raw_pid() > 1);
            fs::write("pid", process::id().to_string()).unwrap();
            kill_process(
                parent,
                if case == "cancel" {
                    Signal::TERM
                } else {
                    Signal::INT
                },
            )
            .unwrap();
            std::thread::sleep(Duration::from_secs(10));
        }
        "slow" if path != "actions/runs/17/attempts/2" => {
            std::thread::sleep(Duration::from_secs(40))
        }
        "held" | "closed" => {
            // Parent observes EOF on a dedicated socket when the helper is
            // gone, independent of when the OS reaps an orphaned process.
            let mut helper = Command::new(env::current_exe().unwrap());
            helper
                .env("PR_PREPARATION_TEST_HOLD", "1")
                .stdin(OwnedFd::from(UnixStream::connect("exit").unwrap()));
            if case == "closed" {
                helper.stdout(Stdio::null()).stderr(Stdio::null());
            }
            eprintln!("before deadline");
            helper.spawn().unwrap();
            if case == "closed" {
                let parent = getppid().unwrap();
                assert!(parent.as_raw_pid() > 1);
                kill_process(parent, Signal::TERM).unwrap();
            }
        }
        _ => {}
    }
}

fn extended_history(case: &str) -> bool {
    matches!(
        case,
        "history" | "compare" | "wrong-first" | "wrong-base" | "wrong-runtime"
    )
}

fn exercise(root: &Path, mode: &str, case: &str, failure: Option<&str>) {
    let workflow = format!("owner/repo/{WORKFLOW}@{REFERENCE}");
    let runtime = if extended_history(case) {
        RUNTIME
    } else {
        BASE
    };
    let source = json!({"repository":"owner/repo","pr":"12","head":HEAD,"merge":MERGE,"base":BASE,
                        "source_run":"17","source_attempt":"2","target_ref":REFERENCE});
    let previous = root.join("issued");
    fs::write(root.join("calls"), "").unwrap();
    let binary = env::var_os("COMPILER_CACHE_PACKAGE")
        .map(|root| Path::new(&root).join("bin/trureturing-compiler-publication"))
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_trureturing-compiler-publication").into());
    let listener = matches!(case, "held" | "closed").then(|| UnixListener::bind("exit").unwrap());
    let mut command = Command::new(binary);
    if mode == "pack-preparation" {
        command.arg(mode).arg(root).arg(&previous);
    } else {
        command.arg("preparation-context").arg(root).arg(mode);
    }
    let permissions = fs::metadata(&previous).unwrap().permissions().mode();
    let started = Instant::now();
    let output = command
        .current_dir(root)
        .env_clear()
        .env("PATH", root)
        .env("PR_SOURCE", source.to_string())
        .env("SOURCE_REF", REFERENCE)
        .env("SOURCE_SHA", MERGE)
        .env("GITHUB_EVENT_NAME", "workflow_dispatch")
        .env("GITHUB_REF", REFERENCE)
        .env("GITHUB_SHA", runtime)
        .env("GITHUB_WORKFLOW_SHA", runtime)
        .env("GITHUB_WORKFLOW_REF", &workflow)
        .env("GITHUB_REPOSITORY", "owner/repo")
        .env("GITHUB_RUN_ID", "28")
        .env("GITHUB_RUN_ATTEMPT", "1")
        .env("GITHUB_OUTPUT", root.join("output"))
        .env("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS", "1")
        .env("PR_PREPARATION_TEST_CASE", case)
        .output()
        .unwrap();
    let elapsed = started.elapsed();
    eprintln!("{mode}/{case}: {:?} in {elapsed:?}", output.status);
    let error = String::from_utf8_lossy(&output.stderr);
    let calls = fs::read_to_string(root.join("calls")).unwrap();
    if let Some(listener) = listener {
        listener.set_nonblocking(true).unwrap();
        let (mut socket, _) = listener.accept().unwrap();
        socket.set_nonblocking(false).unwrap();
        assert_eq!(socket.read(&mut [0]).unwrap(), 0);
        assert!(
            started.elapsed() - elapsed < Duration::from_secs(3),
            "helper still running after supervisor exit"
        );
        fs::remove_file(root.join("exit")).unwrap();
    }
    if matches!(case, "cancel" | "interrupt") {
        let pid = fs::read_to_string(root.join("pid"))
            .unwrap()
            .parse()
            .unwrap();
        assert_eq!(
            rustix::process::test_kill_process(rustix::process::Pid::from_raw(pid).unwrap()),
            Err(rustix::io::Errno::SRCH)
        );
        fs::remove_file(root.join("pid")).unwrap();
    }
    if case == "held" {
        assert!((60..75).contains(&elapsed.as_secs()), "{elapsed:?}");
    }
    if matches!(case, "cancel" | "interrupt" | "closed") {
        assert!(elapsed < Duration::from_secs(8));
        assert_eq!(
            output.status.signal(),
            Some(if case != "interrupt" {
                libc::SIGTERM
            } else {
                libc::SIGINT
            }),
            "{error}"
        );
        assert!(output.stdout.is_empty());
    } else if let Some(reason) = failure {
        assert_eq!(output.status.code(), Some(2), "{mode}/{case}: {error}");
        assert!(output.stdout.is_empty());
        let expected = format!("PR_CACHE_ERROR {reason}");
        if matches!(case, "missing" | "broken") {
            assert!(error.starts_with(&expected), "{case}: {error}");
        } else {
            assert_eq!(error.trim_end(), expected.trim_end(), "{case}");
        }
    } else {
        assert!(output.status.success(), "{mode}/{case}: {error}");
        assert!(error.is_empty());
        let actual: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(
            actual,
            json!({"source":source,"runtime":{"sha":runtime,"workflow_sha":runtime,
            "ref":REFERENCE,"workflow_ref":workflow,"run":"28","attempt":"1"}})
        );
    }
    let expected = match case {
        "missing" => 0,
        "broken" | "nonzero" | "signal" | "cancel" | "interrupt" | "closed" | "held" => 1,
        "wrong-first" => 2,
        "wrong-base" => 3,
        "history" => 5,
        "compare" | "wrong-runtime" => 7,
        _ if failure.is_some() => 2,
        _ => 3,
    };
    assert_eq!(calls.lines().count(), expected, "{mode}/{case}: {calls}");
    assert_eq!(
        fs::read(previous.join("preparation.json")).unwrap(),
        b"previous"
    );
    assert_eq!(
        fs::metadata(&previous).unwrap().permissions().mode(),
        permissions
    );
    assert_eq!(fs::read_dir(&previous).unwrap().count(), 1);
    assert_eq!(fs::read(root.join("output")).unwrap(), b"existing=1\n");
}

fn main() {
    if env::var_os("PR_PREPARATION_TEST_HOLD").is_some() {
        let held = env::var("PR_PREPARATION_TEST_CASE").unwrap() == "held";
        std::thread::sleep(Duration::from_secs(if held { 75 } else { 10 }));
        return;
    }
    if let Ok(case) = env::var("PR_PREPARATION_TEST_CASE") {
        let args = env::args().skip(1).collect::<Vec<_>>();
        match Path::new(&env::args().next().unwrap())
            .file_name()
            .unwrap()
            .to_str()
            .unwrap()
        {
            "git" => git(&args),
            "gh" => gh(&args, &case),
            _ => panic!("unexpected tool"),
        }
        return;
    }
    let root = env::temp_dir().join(format!(
        "pr-{}",
        &uuid::Uuid::new_v4().simple().to_string()[..16]
    ));
    fs::create_dir(&root).unwrap();
    // Keep the socket address short even under a long runner temp path.
    let initial_dir = env::current_dir().unwrap();
    env::set_current_dir(&root).unwrap();
    fs::create_dir(root.join("issued")).unwrap();
    fs::write(root.join("issued/preparation.json"), b"previous").unwrap();
    fs::write(root.join("output"), b"existing=1\n").unwrap();
    symlink(env::current_exe().unwrap(), root.join("git")).unwrap();
    symlink(env::current_exe().unwrap(), root.join("gh")).unwrap();
    let run = |mode, case, failure| exercise(&root, mode, case, failure);
    run("prepare", "open", None);
    run(
        "prepare",
        "unlabelled",
        Some("PR is no longer opted-in for preparation\n"),
    );
    run(
        "prepare",
        "merged",
        Some("PR head or target changed, or PR is no longer open\n"),
    );
    run("pack", "unlabelled", None);
    run("pack", "merged", None);
    for case in ["history", "compare", "large"] {
        run("prepare", case, None);
    }
    for (case, reason) in [
        (
            "wrong-first",
            "commit history does not bind the protected target",
        ),
        ("wrong-base", "B is not in the target history"),
        (
            "wrong-runtime",
            "workflow runtime is outside target history",
        ),
        ("nonzero", "failure �\n"),
        ("signal", "\n"),
        ("broken", "EOF"),
        ("cancel", ""),
        ("interrupt", ""),
        ("closed", ""),
    ] {
        run("pack-preparation", case, Some(reason));
    }
    fs::remove_file(root.join("gh")).unwrap();
    run("prepare", "missing", Some(""));
    symlink(env::current_exe().unwrap(), root.join("gh")).unwrap();
    if env::args().any(|s| s == "--deadlines") {
        run("prepare", "slow", None);
        run(
            "pack-preparation",
            "held",
            Some("before deadline\nGitHub metadata request timed out after 60 seconds\n"),
        );
    }
    run("pack", "open", None);
    env::set_current_dir(initial_dir).unwrap();
    fs::remove_dir_all(root).unwrap();
}
