//! Command boundaries for the installed cold checkpoint publisher.
use std::{env, io, process};

const HEAD: &str = "cccccccccccccccccccccccccccccccccccccccc";

pub fn run(name: &str, args: &[&str]) {
    assert_eq!(env::var("CHECKPOINT_COMMANDS").as_deref(), Ok("1"));
    let stdin = io::read_to_string(io::stdin()).unwrap();
    if name == "git" {
        assert!(stdin.is_empty());
    }
    match (name, args) {
        ("git", ["rev-parse", "--verify", "HEAD"]) => {
            if env::var_os("CHECKPOINT_HEAD_FAILURE").is_some() {
                eprintln!("fixture HEAD failure");
                process::exit(128);
            }
            println!("{HEAD}");
        }
        (
            "git",
            [
                "ls-files",
                "-z",
                "--cached",
                "--others",
                "--exclude-standard",
                "--",
                "D5",
                "Reg",
                "src",
                "Trureturing.lean",
                "tools/lean-inspector",
                "tools/lean-inspector-interface",
            ],
        ) => {
            print!("D5/A.lean\0");
        }
        (
            "git",
            [
                "log",
                "--first-parent",
                "--diff-merges=first-parent",
                "--no-renames",
                "--format=%x1e%s%x00",
                "--name-only",
                "-z",
                "-n2000",
                HEAD,
                "--",
            ],
        ) => {}
        ("lean", ["--deps-json", "--stdin"]) => {
            assert_eq!(stdin, "D5/A.lean\n");
            if env::var_os("CHECKPOINT_HEADER_FAILURE").is_some() {
                eprintln!("fixture header failure");
                process::exit(17);
            }
            let response = r#"{"imports":[{"errors":[],"result":{"imports":[]}}]}"#;
            println!("{response}");
        }
        _ => panic!("unexpected checkpoint command {name} {args:?}"),
    }
}
