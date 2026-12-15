#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
mod archive;
mod canonical;
mod closure;
mod gid;
#[path = "../../../compiler-cache/src/git_inventory.rs"]
mod git_inventory;
mod header;
mod interface;
#[path = "../../../compiler-cache/src/lean_imports.rs"]
mod lean_imports;
mod material;
mod policy;
#[path = "../../../compiler-cache/src/report_glob.rs"]
mod report_glob;
mod scope;
mod snapshot;
mod state;
mod truth;
mod utility;

#[cfg(not(verus_keep_ghost))]
mod deposit {
    use crate::policy::{cache_historical_tools, membership, use_packaged_ledger, Membership};
    use std::env;
    use std::ffi::OsString;
    use std::io::{self, Read, Seek, Write};
    use std::os::unix::process::ExitStatusExt;
    use std::path::{Path, PathBuf};
    use std::process::{Command, ExitStatus, Stdio};

    const PROJECT: &str = "tools/StrataLint.Cli/StrataLint.Cli.csproj";
    const REPORT: &str = ".lake/build/stratalint/delivery-lean-report.json";

    pub struct Failure(pub i32);

    impl From<io::Error> for Failure {
        fn from(error: io::Error) -> Self {
            eprintln!("PLAYBOOK_FAILED {error}");
            Self(if error.kind() == io::ErrorKind::NotFound {
                127
            } else {
                1
            })
        }
    }

    fn code(status: ExitStatus) -> i32 {
        status
            .code()
            .unwrap_or_else(|| 128 + status.signal().unwrap_or(1))
    }

    fn check(command: &mut Command) -> Result<(), Failure> {
        let status = code(command.status()?);
        if status == 0 {
            Ok(())
        } else {
            Err(Failure(status))
        }
    }

    struct Deposit<'a> {
        command: &'a str,
        module: String,
        report: PathBuf,
        managed: Option<PathBuf>,
    }

    fn cli(managed: Option<&Path>, verb: &str) -> Command {
        let mut command = Command::new("dotnet");
        if let Some(managed) = managed {
            command.arg(managed.join("StrataLint.dll"));
            if env::var_os("STRATALINT_LEAN_PRODUCER_DLL").is_none_or(|value| value.is_empty()) {
                command.env(
                    "STRATALINT_LEAN_PRODUCER_DLL",
                    managed.join("StrataLint.Lean.dll"),
                );
            }
        } else {
            command.args([
                "run",
                "--project",
                PROJECT,
                "--configuration",
                "Release",
                "--",
            ]);
        }
        command.arg(verb);
        command
    }

    fn add_module(
        managed: Option<&Path>,
        module: &std::ffi::OsStr,
        report: &std::ffi::OsStr,
    ) -> Command {
        let mut command = cli(managed, "ledger-align");
        command
            .arg("--add")
            .arg(module)
            .arg("--candidate-lean-report")
            .arg(report);
        command
    }

    fn apply_plan(
        command: &mut Command,
        add: Option<&str>,
        selectors: &[&str],
    ) -> Result<(), Failure> {
        use crate::state::Action;
        let writer = env::current_exe()?;
        let verifier = writer.with_file_name("trureturing-scoped-report");
        if !verifier.is_file() {
            eprintln!("LEDGER_ALIGN_FAILED missing installed Golden report verifier");
            return Err(Failure(2));
        }
        let output = command
            .env("TRURETURING_DEPOSIT_MEASUREMENTS", writer)
            .env("TRURETURING_DEPOSIT_IDENTITIES", verifier)
            .arg(if add.is_some() {
                "--prepare-add"
            } else {
                "--prepare-repin"
            })
            .stderr(Stdio::inherit())
            .output()?;
        if !output.status.success() {
            io::stdout().write_all(&output.stdout)?;
            return Err(Failure(code(output.status)));
        }
        let root = Path::new(".");
        let counts = match add {
            Some(module) => {
                crate::state::apply_add(root, module, &output.stdout).map(|action| match action {
                    Action::Add => (0, 1, 0),
                    Action::Update => (1, 0, 0),
                    Action::Unchanged => (0, 0, 1),
                    Action::Conflict => unreachable!(),
                })
            }
            None => crate::state::apply_repin(root, selectors, &output.stdout)
                .map(|changed| (changed, 0, selectors.len() - changed)),
        };
        let (changed, added, unchanged) = counts.map_err(|error| {
            println!(
                "LEDGER_ALIGN selectors_considered=0 changed=0 added=0 unchanged=0 conflicts=1"
            );
            eprintln!("LEDGER_ALIGN_FAILED {error}");
            Failure(2)
        })?;
        let considered = changed + added + unchanged;
        println!("LEDGER_ALIGN selectors_considered={considered} changed={changed} added={added} unchanged={unchanged} conflicts=0");
        Ok(())
    }

    fn valid_repin(args: &[OsString]) -> bool {
        let (pairs, []) = args.as_chunks::<2>() else {
            return false;
        };
        let mut selectors = 0;
        let mut report = false;
        for [option, value] in pairs {
            if value.is_empty() || value.as_encoded_bytes().starts_with(b"--") {
                return false;
            }
            match option.to_str() {
                Some("--selector") => selectors += 1,
                Some("--candidate-lean-report") if !report => report = true,
                _ => return false,
            }
        }
        selectors > 0 && report
    }

    fn research_align(managed: &Path, args: &[OsString]) -> Result<Command, Failure> {
        let first_freeze = matches!(args, [add, _, candidate, _]
            if add == "--add" && candidate == "--candidate-lean-report");
        if !first_freeze && !valid_repin(args) {
            eprintln!("usage: trureturing-lean-deposit ledger-align (--add MODULE | --selector MODULE [--selector MODULE ...]) --candidate-lean-report REPORT");
            return Err(Failure(2));
        }
        // The first-freeze writer honors the host's standalone measurement tool.
        // The re-pin writer remeasures surviving declarations with recorded libraries.
        let managed = if first_freeze {
            managed.to_path_buf()
        } else {
            managed.with_file_name("repin-managed")
        };
        let mut command = cli(Some(&managed), "ledger-align");
        command.args(args);
        Ok(command)
    }

    impl Deposit<'_> {
        fn step(&self, label: &str, child: &mut Command) -> Result<(), Failure> {
            eprintln!("PLAYBOOK_STEP command={} detail={label}", self.command);
            check(child.env("STRATALINT_LEAN_REPORT", &self.report))
        }

        fn frozen(&self) -> Result<Membership, Failure> {
            if self.managed.is_some() {
                return Ok(crate::state::membership(Path::new("."), &self.module));
            }
            // The ledger returns a silent status 1 only for absent membership.
            // Capture both streams in their write order, including launcher diagnostics.
            let mut output = tempfile::tempfile()?;
            let status = cli(self.managed.as_deref(), "ledger-frozen")
                .args(["--target", &self.module])
                .env("STRATALINT_LEAN_REPORT", &self.report)
                .stdout(output.try_clone()?)
                .stderr(output.try_clone()?)
                .status()?;
            output.rewind()?;
            let mut bytes = Vec::new();
            output.read_to_end(&mut bytes)?;
            while bytes.last() == Some(&b'\n') {
                bytes.pop();
            }
            if !bytes.is_empty() {
                let mut stderr = io::stderr().lock();
                stderr.write_all(&bytes)?;
                stderr.write_all(b"\n")?;
            }
            Ok(membership(code(status), !bytes.is_empty()))
        }

        fn run(&self, base: &str, target: &str) -> Result<(), Failure> {
            let resolved = Command::new("git")
                .args([
                    "rev-parse",
                    "--verify",
                    "--end-of-options",
                    &format!("{base}^{{commit}}"),
                ])
                .output()?;
            if !resolved.status.success() {
                eprintln!("PLAYBOOK_INVALID base does not resolve to a commit: {base}");
                return Err(Failure(2));
            }
            let sha = std::str::from_utf8(&resolved.stdout)
                .map_err(|_| io::Error::other("invalid commit ID from git"))?
                .trim_end();
            let tracked = Command::new("git")
                .args(["cat-file", "-e", &format!("{sha}:{}", self.module)])
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status()?
                .success();
            if !tracked {
                let mirror = format!("Blueprint/{target}.md");
                if !Path::new(&mirror).is_file() {
                    eprintln!("PLAYBOOK_INVALID missing Blueprint mirror: {mirror}; run make emit");
                    return Err(Failure(1));
                }
            }
            let targets = format!("LEAN_TARGETS={}", target.replace('/', "."));
            self.step(
                "lean-report-prepare",
                Command::new("make").args(["lean-report-prepare", &targets]),
            )?;
            self.step(
                "lean-report-scoped",
                Command::new("make")
                    .args(["lean-report-scoped", &targets])
                    .arg(format!("LEAN_REPORT={}", self.report.display())),
            )?;
            if cache_historical_tools(
                self.managed.is_some(),
                Path::new("Meta/tools-release.json").is_file(),
            ) {
                check(
                    Command::new("python3")
                        .args([".github/scripts/install-tools.py", "--cache-revision", sha])
                        .env("STRATALINT_LEAN_REPORT", &self.report),
                )?;
            }
            let mut header = cli(self.managed.as_deref(), "deposit-header-check");
            header.args(["--target", &self.module, "--protected-base", sha]);
            if self.managed.is_some() {
                eprintln!(
                    "PLAYBOOK_STEP command={} detail=deposit-header-check",
                    self.command
                );
                let facts = header
                    .arg("--prepare-header")
                    .env("STRATALINT_DEPOSIT_HEADER_INPUT", "utility-v1")
                    .env("STRATALINT_LEAN_REPORT", &self.report)
                    .stderr(Stdio::inherit())
                    .output()?;
                if !facts.status.success() {
                    io::stdout().write_all(&facts.stdout)?;
                    return Err(Failure(code(facts.status)));
                }
                match crate::header::check(&self.module, sha, &facts.stdout) {
                    Ok(()) => println!("DEPOSIT_HEADER_CHECKED SL-012 {}", self.module),
                    Err(crate::header::Error::Rejected(reason)) => {
                        println!("{reason}");
                        return Err(Failure(1));
                    }
                    Err(crate::header::Error::Invalid(reason)) => {
                        eprintln!("DEPOSIT_HEADER_CHECK_INVALID {reason}");
                        return Err(Failure(2));
                    }
                }
            } else {
                self.step("deposit-header-check", &mut header)?;
            }
            {
                let mut manifest = tempfile::Builder::new()
                    .prefix("deposit-scribe-paths.")
                    .tempfile()?;
                manifest.write_all(self.module.as_bytes())?;
                manifest.write_all(&[0])?;
                self.step(
                    "emit",
                    Command::new("make")
                        .arg("emit")
                        .arg(format!("PATHS={}", manifest.path().display())),
                )?;
            }
            match self.frozen()? {
                Membership::Failed(status) => return Err(Failure(status)),
                Membership::Present => {
                    // Preserve the membership-precheck and skipped-writer notifications.
                    for _ in 0..2 {
                        eprintln!(
                            "PLAYBOOK_SKIP command=deposit detail=module-already-frozen path={}",
                            self.module
                        );
                    }
                }
                Membership::Absent => {
                    let mut add = add_module(
                        self.managed.as_deref(),
                        self.module.as_ref(),
                        REPORT.as_ref(),
                    );
                    let label = format!("ledger-align --add {}", self.module);
                    if self.managed.is_some() {
                        eprintln!("PLAYBOOK_STEP command={} detail={label}", self.command);
                        apply_plan(
                            add.env("STRATALINT_LEAN_REPORT", &self.report),
                            Some(&self.module),
                            &[],
                        )?;
                    } else {
                        self.step(&label, &mut add)?;
                    }
                    if self.frozen()? != Membership::Present {
                        eprintln!(
                            "PLAYBOOK_INVALID ledger align did not freeze target module: {}",
                            self.module
                        );
                        return Err(Failure(1));
                    }
                }
            }
            Ok(())
        }
    }

    pub fn execute() -> Result<(), Failure> {
        let args: Vec<_> = env::args_os().skip(1).collect();
        if matches!(args.as_slice(), [verb] if verb == "inventory-frozen" || verb == "inventory-frozen-all")
        {
            return crate::snapshot::snapshot(
                args[0] == "inventory-frozen-all",
                io::stdout().lock(),
            )
            .map_err(|reason| {
                eprintln!("LEDGER_INVENTORY_INVALID {reason}");
                Failure(2)
            });
        }
        if matches!(args.as_slice(), [verb] if verb == "scope-frozen") {
            return crate::scope::select(io::stdin().lock(), io::stdout().lock()).map_err(
                |reason| {
                    eprintln!("LEDGER_SCOPE_INVALID {reason}");
                    Failure(2)
                },
            );
        }
        if matches!(args.as_slice(), [verb] if verb == "check-scoped-report") {
            let count = crate::closure::report(io::stdin().lock()).map_err(|reason| {
                eprintln!("LEDGER_REPORT_INVALID {reason}");
                Failure(2)
            })?;
            println!("accepted {count}");
            return Ok(());
        }
        if matches!(args.as_slice(), [verb] if verb == "project-frozen") {
            return crate::truth::project(io::stdin().lock(), io::stdout().lock()).map_err(
                |reason| {
                    eprintln!("LEDGER_PROJECTION_INVALID {reason}");
                    Failure(2)
                },
            );
        }
        if matches!(args.as_slice(), [verb] if verb == "check-scoped-closure") {
            let count = crate::closure::check(io::stdin().lock()).map_err(|reason| {
                eprintln!("LEDGER_CLOSURE_INVALID {reason}");
                Failure(2)
            })?;
            println!("accepted {count}");
            return Ok(());
        }
        if matches!(args.as_slice(), [verb] if verb == "check-materials") {
            let count = crate::material::check(io::stdin().lock()).map_err(|reason| {
                eprintln!("LEDGER_MATERIAL_INVALID {reason}");
                Failure(2)
            })?;
            println!("accepted {count}");
            return Ok(());
        }
        if let [verb, mode, tool] = args.as_slice() {
            if verb == "measure-frozen" && (mode == "--pinned" || mode == "--agent-root") {
                return crate::state::measure(
                    io::stdin().lock(),
                    io::stdout().lock(),
                    Path::new(tool),
                    mode == "--pinned",
                )
                .map_err(|reason| {
                    eprintln!("LEDGER_MEASUREMENT_INVALID {reason}");
                    Failure(2)
                });
            }
        }
        if let [verb, directory] = args.as_slice() {
            if verb == "select-frozen-interface" {
                return crate::interface::snapshot(
                    io::stdin().lock(),
                    io::stdout().lock(),
                    Path::new(directory),
                )
                .map_err(|reason| {
                    eprintln!("LEDGER_INTERFACE_INVALID {reason}");
                    Failure(2)
                });
            }
            if verb == "prepare-frozen" && (directory == "--add" || directory == "--repin") {
                return crate::state::prepare(
                    io::stdin().lock(),
                    io::stdout().lock(),
                    directory == "--repin",
                )
                .map_err(|reason| {
                    eprintln!("LEDGER_PLAN_INVALID {reason}");
                    Failure(2)
                });
            }
            if verb == "read-scoped-report" {
                return crate::archive::read(
                    Path::new(directory),
                    io::stdin().lock(),
                    io::stdout().lock(),
                )
                .map_err(|reason| {
                    eprintln!("LEDGER_REPORT_INVALID {reason}");
                    Failure(2)
                });
            }
            if verb == "check-measurements" {
                return crate::state::check_batch(Path::new(directory)).map_err(|reason| {
                    eprintln!("LEDGER_MEASUREMENT_INVALID {reason}");
                    Failure(2)
                });
            }
        }
        if matches!(args.as_slice(), [verb] if verb == "first-freeze-utility") {
            return crate::utility::first_freeze().map_err(|reason| {
                eprintln!("FIRST_FREEZE_UTILITY_INVALID {reason}");
                Failure(2)
            });
        }
        if let [verb, ledger_args @ ..] = args.as_slice() {
            if verb == "ledger-align" {
                let managed = env::current_exe()?.with_file_name("managed");
                let mut child = research_align(&managed, ledger_args)?;
                if ledger_args[0] == "--add" {
                    return apply_plan(
                        &mut child,
                        Some(ledger_args[1].to_str().ok_or(Failure(2))?),
                        &[],
                    );
                }
                let modules = ledger_args
                    .chunks_exact(2)
                    .filter(|pair| pair[0] == "--selector")
                    .map(|pair| pair[1].to_str().ok_or(Failure(2)))
                    .collect::<Result<Vec<_>, _>>()?;
                return apply_plan(&mut child, None, &modules);
            }
        }
        let (required, args) = match args.as_slice() {
            [flag, rest @ ..] if flag == "--packaged" => (true, rest),
            args => (false, args),
        };
        let [Some(action @ ("deposit" | "deposit-uncovered")), Some(base), Some(gid)] =
            args.iter().map(|v| v.to_str()).collect::<Vec<_>>()[..]
        else {
            eprintln!(
                "usage: trureturing-lean-deposit [--packaged] deposit|deposit-uncovered BASE GID"
            );
            return Err(Failure(2));
        };
        if env::var_os("ATOM_ID").is_some() {
            eprintln!("usage: trureturing-lean-deposit {action} BASE GID");
            return Err(Failure(2));
        }
        let target = gid.rsplit_once('.').map(|(module, _)| module);
        let module = target.map(|value| format!("{value}.lean"));
        let Some((target, module)) = target.zip(module).filter(|(_, source)| {
            gid.starts_with("D5/")
                && !gid.chars().any(char::is_whitespace)
                && Path::new(source).is_file()
        }) else {
            eprintln!("PLAYBOOK_INVALID GID does not resolve to a Lean module: {gid}");
            return Err(Failure(2));
        };
        let managed = env::current_exe()?.with_file_name("managed");
        // Only the standalone executable supports a host project. A historical
        // Tools pin must not select the implementation of the current writer.
        let managed = if use_packaged_ledger(required, managed.try_exists()?) {
            if !managed.join("StrataLint.dll").is_file() {
                eprintln!("PLAYBOOK_INVALID missing packaged frozen state writer");
                return Err(Failure(2));
            }
            Some(managed)
        } else {
            None
        };
        let job = Deposit {
            managed,
            command: action,
            module,
            report: env::current_dir()?.join(REPORT),
        };
        job.run(if base.is_empty() { "origin/dev" } else { base }, target)?;
        eprintln!("PLAYBOOK_DEPOSIT_FROZEN gid={gid}");
        Ok(())
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        fn command(args: &[&str]) -> Result<Command, Failure> {
            let args: Vec<_> = args.iter().map(OsString::from).collect();
            research_align(Path::new("installed package/managed"), &args)
        }

        #[test]
        fn research_ledger_forwards_repin_and_first_freeze_arguments() {
            for (directory, args) in [
                (
                    "repin-managed",
                    &[
                        "--selector",
                        "D5/Z.lean",
                        "--selector",
                        "D5/A.lean",
                        "--candidate-lean-report",
                        "scoped report.json",
                    ][..],
                ),
                (
                    "repin-managed",
                    &[
                        "--candidate-lean-report",
                        "report.json",
                        "--selector",
                        "D5/A.lean",
                    ],
                ),
                (
                    "managed",
                    &[
                        "--add",
                        "D5/A.lean",
                        "--candidate-lean-report",
                        "report.json",
                    ],
                ),
            ] {
                let child = command(args).unwrap_or_else(|_| panic!("rejected {args:?}"));
                assert_eq!(child.get_program(), "dotnet");
                assert!(child.get_args().eq([
                    format!("installed package/{directory}/StrataLint.dll").as_str(),
                    "ledger-align"
                ]
                .into_iter()
                .chain(args.iter().copied())));
            }
        }

        #[test]
        fn research_ledger_rejects_incomplete_and_mixed_requests() {
            for args in [
                &["--selector", "D5/A.lean"][..],
                &["--selector", "D5/A.lean", "--candidate-lean-report"],
                &[
                    "--selector",
                    "--add",
                    "--candidate-lean-report",
                    "report.json",
                ],
                &["--candidate-lean-report", "report.json"],
                &[
                    "--selector",
                    "D5/A.lean",
                    "--candidate-lean-report",
                    "report.json",
                    "--candidate-lean-report",
                    "other.json",
                ],
                &[
                    "--selector",
                    "D5/A.lean",
                    "--add",
                    "D5/B.lean",
                    "--candidate-lean-report",
                    "report.json",
                ],
                &[
                    "--selector",
                    "D5/A.lean",
                    "--refresh-annotations",
                    "--candidate-lean-report",
                    "report.json",
                ],
            ] {
                assert!(matches!(command(args), Err(Failure(2))), "{args:?}");
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
fn main() {
    if let Err(error) = deposit::execute() {
        std::process::exit(error.0);
    }
}

#[cfg(any(test, verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn command_cases() -> &'static str {
    include_str!("../../../tests/deposit.py")
}

#[cfg(test)]
mod admission_tests {
    use super::policy::{membership, Membership};

    #[test]
    fn ledger_query_matches_command_cases() {
        let cases = super::command_cases()
            .lines()
            .find_map(|line| line.strip_prefix("QUERY_CASES = \""))
            .unwrap()
            .strip_suffix('"')
            .unwrap();
        for case in cases.split_whitespace() {
            let mut fields = case.split(':');
            let status = fields.next().unwrap().parse().unwrap();
            let diagnostic = fields.next().unwrap() == "1";
            let expected = match fields.next().unwrap() {
                "absent" => Membership::Absent,
                "present" => Membership::Present,
                code => Membership::Failed(code.parse().unwrap()),
            };
            assert_eq!(membership(status, diagnostic), expected, "{case}");
        }
    }
}
