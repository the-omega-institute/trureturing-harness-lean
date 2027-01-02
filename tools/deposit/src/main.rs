#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
mod archive;
mod assembly;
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
mod native;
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
    use crate::state::Mode;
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
        packaged: bool,
    }

    fn cli(verb: &str) -> Command {
        let mut command = Command::new("dotnet");
        command.args([
            "run",
            "--project",
            PROJECT,
            "--configuration",
            "Release",
            "--",
            verb,
        ]);
        command
    }

    fn add_module(module: &std::ffi::OsStr, report: &std::ffi::OsStr) -> Command {
        let mut command = cli("ledger-align");
        command
            .arg("--add")
            .arg(module)
            .arg("--candidate-lean-report")
            .arg(report);
        command
    }

    fn apply_plan(report: &Path, modules: &[&str], mode: Mode) -> Result<(), Failure> {
        use crate::state::Action;
        let root = Path::new(".");
        let counts = crate::native::prepare(report, modules, mode).and_then(|plans| {
            if mode != Mode::Add {
                let changed = crate::state::apply_repin(root, modules, &plans)?;
                Ok((changed, 0, modules.len() - changed))
            } else {
                Ok(match crate::state::apply_add(root, modules[0], &plans)? {
                    Action::Add => (0, 1, 0),
                    Action::Update => (1, 0, 0),
                    Action::Unchanged => (0, 0, 1),
                    Action::Conflict => unreachable!(),
                })
            }
        });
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

    pub(super) const CHECKER: &str = "trureturing-ci-check";
    pub(super) const VERIFIER: &str = "trureturing-scoped-report";

    // A dangling link is a broken package, not an unpackaged invocation.
    fn present(path: &Path) -> io::Result<bool> {
        match path.symlink_metadata() {
            Ok(_) => Ok(true),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(false),
            Err(e) => Err(e),
        }
    }

    fn available(path: &Path) -> bool {
        use rustix::fs::{access, Access};
        let regular = path.symlink_metadata().is_ok_and(|m| m.is_file());
        crate::policy::usable_companion(regular, regular && access(path, Access::EXEC_OK).is_ok())
    }

    pub(super) fn companion(name: &str) -> io::Result<PathBuf> {
        let path = env::current_exe()?.canonicalize()?.with_file_name(name);
        if !available(&path) {
            return Err(io::Error::other(if name == VERIFIER {
                "missing installed Golden report verifier"
            } else {
                "missing installed FILEMAP policy checker"
            }));
        }
        Ok(path)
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

    fn research_align(args: &[OsString]) -> Result<(&Path, Vec<&str>, Mode), Failure> {
        let (refresh, args) = match args {
            [flag, rest @ ..] if flag == "--refresh-annotations" => (true, rest),
            _ => (false, args),
        };
        let first_freeze = matches!(args, [add, module, candidate, report]
            if add == "--add" && candidate == "--candidate-lean-report"
            && !module.is_empty() && !report.is_empty() && !report.as_encoded_bytes().starts_with(b"--"));
        if (refresh || !first_freeze) && !valid_repin(args) {
            eprintln!("usage: trureturing-lean-deposit ledger-align (--add MODULE | [--refresh-annotations] --selector MODULE [--selector MODULE ...]) --candidate-lean-report REPORT");
            return Err(Failure(2));
        }
        let mut modules = Vec::new();
        let mut report = None;
        for pair in args.chunks_exact(2) {
            if pair[0] == "--candidate-lean-report" {
                report = Some(Path::new(&pair[1]));
            } else {
                modules.push(pair[1].to_str().ok_or(Failure(2))?);
            }
        }
        let mode = if first_freeze {
            Mode::Add
        } else if refresh {
            Mode::Refresh
        } else {
            Mode::Repin
        };
        Ok((report.ok_or(Failure(2))?, modules, mode))
    }

    impl Deposit<'_> {
        fn step(&self, label: &str, child: &mut Command) -> Result<(), Failure> {
            eprintln!("PLAYBOOK_STEP command={} detail={label}", self.command);
            check(child.env("STRATALINT_LEAN_REPORT", &self.report))
        }

        fn frozen(&self) -> Result<Membership, Failure> {
            if self.packaged {
                return Ok(crate::state::membership(Path::new("."), &self.module));
            }
            // The ledger returns a silent status 1 only for absent membership.
            // Capture both streams in their write order, including launcher diagnostics.
            let mut output = tempfile::tempfile()?;
            let status = cli("ledger-frozen")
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
                self.packaged,
                Path::new("Meta/tools-release.json").is_file(),
            ) {
                check(
                    Command::new("python3")
                        .args([".github/scripts/install-tools.py", "--cache-revision", sha])
                        .env("STRATALINT_LEAN_REPORT", &self.report),
                )?;
            }
            if self.packaged {
                eprintln!(
                    "PLAYBOOK_STEP command={} detail=deposit-header-check",
                    self.command
                );
                match crate::header::check(&self.module, sha, &self.report) {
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
                let mut header = cli("deposit-header-check");
                header.args(["--target", &self.module, "--protected-base", sha]);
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
                    let label = format!("ledger-align --add {}", self.module);
                    if self.packaged {
                        eprintln!("PLAYBOOK_STEP command={} detail={label}", self.command);
                        apply_plan(&self.report, &[&self.module], Mode::Add)?;
                    } else {
                        let mut add = add_module(self.module.as_ref(), REPORT.as_ref());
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
        if let [verb, module] = args.as_slice() {
            if verb == "membership" {
                let Some((module, path)) = module
                    .to_str()
                    .and_then(|m| crate::state::relative_path(m).ok().map(|path| (m, path)))
                else {
                    eprintln!("USAGE: StrataLint ledger-frozen --target D5/.../*.lean");
                    return Err(Failure(2));
                };
                let literal = format!(":(literal){path}");
                let entries = crate::git_inventory::inventory(&[&literal], false).map_err(|e| {
                    eprintln!("LEDGER_FROZEN_INVALID {e}");
                    Failure(2)
                })?;
                if !entries.contains_key(&path) {
                    return Err(Failure(1));
                }
                return match crate::state::membership(Path::new("."), module) {
                    Membership::Present => Ok(()),
                    Membership::Absent => Err(Failure(1)),
                    Membership::Failed(code) => Err(Failure(code)),
                };
            }
        }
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
        if let [verb, destination, previous] = args.as_slice() {
            if verb == "assemble-publication-report" {
                return crate::assembly::assemble(
                    io::stdin().lock(),
                    Path::new(destination),
                    Path::new(previous),
                )
                .map_err(|reason| {
                    eprintln!("PUBLICATION_REPORT_INVALID {reason}");
                    Failure(2)
                });
            }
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
        if matches!(args.as_slice(), [verb] if verb == "check-scoped-closure" || verb == "check-publication-closure")
        {
            let count =
                crate::closure::check(io::stdin().lock(), args[0] == "check-publication-closure")
                    .map_err(|reason| {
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
                let (report, modules, mode) = research_align(ledger_args)?;
                return apply_plan(report, &modules, mode);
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
        let exe = env::current_exe()?.canonicalize()?;
        let checker = exe.with_file_name(CHECKER);
        let verifier = exe.with_file_name(VERIFIER);
        let packaged = use_packaged_ledger(required, present(&checker)? || present(&verifier)?);
        if packaged && (!available(&checker) || !available(&verifier)) {
            eprintln!("PLAYBOOK_INVALID missing packaged policy checker or report verifier");
            return Err(Failure(2));
        }
        let job = Deposit {
            packaged,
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

        #[test]
        fn companions_must_be_physical_executables() {
            use std::fs::{self, Permissions};
            use std::os::unix::fs::{symlink, PermissionsExt};

            let dir = tempfile::tempdir().unwrap();
            let other = dir.path().join("other");
            fs::write(&other, b"").unwrap();
            fs::set_permissions(&other, Permissions::from_mode(0o700)).unwrap();
            for name in [CHECKER, VERIFIER] {
                let path = dir.path().join(name);
                assert!(!present(&path).unwrap());
                assert!(!available(&path));
                symlink("absent", &path).unwrap();
                assert!(present(&path).unwrap());
                assert!(!available(&path));
                fs::remove_file(&path).unwrap();
                symlink(&other, &path).unwrap();
                assert!(!available(&path), "redirected {name}");
                fs::remove_file(&path).unwrap();
                fs::write(&path, b"").unwrap();
                fs::set_permissions(&path, Permissions::from_mode(0o600)).unwrap();
                assert!(!available(&path), "disabled {name}");
                fs::set_permissions(&path, Permissions::from_mode(0o700)).unwrap();
                assert!(available(&path), "restored {name}");
            }
        }

        fn command(args: &[&str]) -> Result<(PathBuf, Vec<String>, Mode), Failure> {
            let args: Vec<_> = args.iter().map(OsString::from).collect();
            let (report, modules, repin) = research_align(&args)?;
            Ok((
                report.into(),
                modules.into_iter().map(str::to_owned).collect(),
                repin,
            ))
        }

        #[test]
        fn research_ledger_preserves_repin_and_first_freeze_arguments() {
            for (args, modules, repin) in [
                (
                    &[
                        "--selector",
                        "D5/Z.lean",
                        "--selector",
                        "D5/A.lean",
                        "--candidate-lean-report",
                        "scoped report.json",
                    ][..],
                    vec!["D5/Z.lean", "D5/A.lean"],
                    Mode::Repin,
                ),
                (
                    &[
                        "--candidate-lean-report",
                        "scoped report.json",
                        "--selector",
                        "D5/A.lean",
                    ],
                    vec!["D5/A.lean"],
                    Mode::Repin,
                ),
                (
                    &[
                        "--add",
                        "D5/A.lean",
                        "--candidate-lean-report",
                        "scoped report.json",
                    ],
                    vec!["D5/A.lean"],
                    Mode::Add,
                ),
                (
                    &[
                        "--refresh-annotations",
                        "--candidate-lean-report",
                        "scoped report.json",
                        "--selector",
                        "D5/A.lean",
                    ],
                    vec!["D5/A.lean"],
                    Mode::Refresh,
                ),
            ] {
                let (file, selected, refresh) =
                    command(args).unwrap_or_else(|_| panic!("rejected {args:?}"));
                assert_eq!(file, Path::new("scoped report.json"));
                assert_eq!(selected, modules);
                assert_eq!(refresh, repin);
            }
        }

        #[test]
        fn research_ledger_rejects_incomplete_and_mixed_requests() {
            for args in [
                &["--selector", "D5/A.lean"][..],
                &[
                    "--refresh-annotations",
                    "--add",
                    "D5/A.lean",
                    "--candidate-lean-report",
                    "report.json",
                ],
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
