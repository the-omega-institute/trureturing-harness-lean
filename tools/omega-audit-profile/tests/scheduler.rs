//! Exercise the shipped CLI with this test executable as the only command on PATH.
use serde_json::json;
use std::{
    env, fs,
    io::{self, Write},
    os::unix::fs::symlink,
    path::{Path, PathBuf},
    process::{Command, ExitCode, Output, Stdio},
};

fn scheduler() -> ExitCode {
    assert_eq!(
        env::args().skip(1).collect::<Vec<_>>(),
        ["allocate-batches"]
    );
    let request: serde_json::Value = serde_json::from_reader(io::stdin().lock()).unwrap();
    assert_eq!(
        request,
        json!({
            "seconds": 83, "minimum_batch_size": 8, "displaced_stage": 2,
            "waves": [[], [], [{"id":"2-0", "size":1, "load":0, "stage":0, "tail_weight":0}]]
        })
    );
    let reply = json!({"2-0":{"seconds":83, "stage":0, "deferred":false}});
    match env::var("REPLY").unwrap().as_str() {
        "ok" => println!("{reply}"),
        "reject" => {
            println!("{reply}");
            eprintln!("scheduler declined");
            return ExitCode::from(17);
        }
        "broken" => print!("{{"),
        _ => panic!("unexpected invocation"),
    }
    ExitCode::SUCCESS
}

struct Fixture(PathBuf);

impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

impl Fixture {
    fn new() -> Self {
        let root = env::temp_dir().join(format!("audit-scheduler-{}", std::process::id()));
        fs::create_dir(&root).unwrap();
        let fixture = Self(root);
        symlink(env::current_exe().unwrap(), fixture.0.join("chrono-ci")).unwrap();
        fs::write(
            fixture.0.join("plan.json"),
            br#"{"compiler_dag":{"units":{"k":{"kind":"compile","deps":[]}}}}"#,
        )
        .unwrap();
        fixture
    }

    fn run(&self, reply: &str) -> Output {
        let mut child = Command::new(env!("CARGO_BIN_EXE_trureturing-omega-audit-profile"))
            .current_dir(&self.0)
            .env_clear()
            .env("PATH", &self.0)
            .env("REPLY", reply)
            .args(["allocate", "plan.json", "83.75"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(br#"[[],[],[["k"]]]"#)
            .unwrap();
        child.wait_with_output().unwrap()
    }

    fn success(&self) {
        let result = self.run("ok");
        assert_eq!(result.status.code(), Some(0), "{result:?}");
        assert!(result.stderr.is_empty());
        assert_eq!(
            result.stdout,
            br#"{"2-0":{"wave":2,"keys":["k"],"seconds":83}}"#
        );
    }
}

fn main() -> ExitCode {
    let program = env::args_os().next().unwrap();
    if Path::new(&program).file_name().unwrap() == "chrono-ci" {
        return scheduler();
    }
    let fixture = Fixture::new();
    fixture.success();
    for (case, expected) in [
        ("reject", "scheduler declined\nOmega audit profile: compute allowance allocation failed (exit status: 17)"),
        ("broken", "Omega audit profile: EOF while parsing an object"),
    ] {
        let result = fixture.run(case);
        assert_eq!(result.status.code(), Some(2), "{result:?}");
        assert!(result.stdout.is_empty());
        assert!(String::from_utf8(result.stderr).unwrap().starts_with(expected), "{case}");
        fixture.success();
    }
    println!("Scheduler command verified. Arguments and stdin matched. Exit 17 and malformed output rejected. Both recoveries passed.");
    ExitCode::SUCCESS
}
