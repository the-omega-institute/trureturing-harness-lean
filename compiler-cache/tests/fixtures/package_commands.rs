//! Private Git, Lean and curl commands for checkpoint and catalog tests.
mod checkpoint_commands;
use std::env;
use std::fs;
use std::io::{self, Read, Write};
use std::path::Path;

fn git(args: &[&str]) {
    assert_eq!(args, ["rev-parse", "HEAD"]);
    fs::File::create_new("head-read").unwrap();
    print!(
        "{}",
        fs::read_to_string(env::var_os("CATALOG_HEAD").unwrap()).unwrap()
    );
}

fn curl(args: &[&str]) {
    let index = (0..)
        .find(|n| !Path::new(&format!("request-{n}")).exists())
        .unwrap();
    let mut log = fs::File::create_new(format!("request-{index}")).unwrap();
    assert!(env::var_os("GH_TOKEN").is_none() && env::var_os("GITHUB_TOKEN").is_none());
    let mut auth = String::new();
    io::stdin().read_to_string(&mut auth).unwrap();
    assert_eq!(auth, "Authorization: Bearer local-fixture\n");
    log.write_all(args.join("\0").as_bytes()).unwrap();
    io::stdout()
        .write_all(&fs::read(format!("response-{index}")).unwrap())
        .unwrap();
}

fn main() {
    let argv: Vec<_> = env::args().collect();
    let args: Vec<_> = argv[1..].iter().map(String::as_str).collect();
    match Path::new(&argv[0]).file_name().unwrap().to_str().unwrap() {
        name @ ("git" | "lean") if env::var_os("CHECKPOINT_COMMANDS").is_some() => {
            checkpoint_commands::run(name, &args)
        }
        "git" => git(&args),
        "curl" => curl(&args),
        name if name.starts_with("package_commands-") => {
            if let ["--stage", destination] = args.as_slice() {
                fs::copy(env::current_exe().unwrap(), destination).unwrap();
            }
        }
        _ => panic!("unexpected command"),
    }
}
