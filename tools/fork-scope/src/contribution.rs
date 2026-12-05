#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// If either observation fails the contribution must stop before running its producers.
#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed == (linked && ancestor)))]
pub fn allow_contribution(linked: bool, ancestor: bool) -> bool {
    linked && ancestor
}

#[cfg(not(verus_keep_ghost))]
pub use runtime::run;

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use crate::{module_path, select};
    use serde_json::{json, Value};
    use std::collections::BTreeSet;
    use std::env;
    use std::error::Error;
    use std::ffi::OsStr;
    use std::fs;
    use std::io::Write;
    use std::path::{Component, Path, PathBuf};
    use std::process::Command;

    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    const AUDIT: &str = "http:trureturing-scribe-fork-audit";

    fn output(command: &mut Command) -> Result<String> {
        let result = command.output()?;
        if !result.status.success() {
            return Err(format!(
                "{command:?} exited {}: {}",
                result.status,
                String::from_utf8_lossy(&result.stderr).trim()
            )
            .into());
        }
        Ok(String::from_utf8(result.stdout)?)
    }

    fn execute(command: &mut Command) -> Result<()> {
        let status = command.status()?;
        if status.success() {
            Ok(())
        } else {
            Err(format!("{command:?} exited {status}").into())
        }
    }

    fn git(args: &[&str]) -> Result<String> {
        Ok(output(Command::new("git").args(args))?
            .trim_end_matches(['\r', '\n'])
            .into())
    }

    fn installed(config: &Path, tool: &str, bin: &str) -> Command {
        let mut command = Command::new("mise");
        command
            .arg("-C")
            .arg(config)
            .args(["exec", tool, "--", bin]);
        command
    }

    fn scope(base: &str, modules: &[String], root: &Path) -> Result<Value> {
        if root.join(".config/mise/conf.d/fork-scope.toml").is_file() {
            let value = output(
                installed(
                    root,
                    "http:trureturing-fork-scope",
                    "trureturing-fork-scope",
                )
                .env("MISE_ACTIVATE_AGGRESSIVE", "1")
                .arg(base)
                .args(modules),
            )?;
            return Ok(serde_json::from_str(&value)?);
        }
        select(base, modules)
    }

    fn interface_inventory(root: &Path) -> Result<PathBuf> {
        let config = root
            .join(
                env::var_os("TRURETURING_REG_CONFIG_DIR")
                    .unwrap_or_else(|| ".config/mise/conf.d".into()),
            )
            .canonicalize()?;
        let tool = output(
            Command::new("mise")
                .arg("-C")
                .arg(&config)
                .args([
                    "which",
                    "trureturing-interface-inventory",
                    "--tool",
                    "http:trureturing-interface-inventory",
                ])
                .env("MISE_OVERRIDE_CONFIG_FILENAMES", "reg-interface.toml")
                .env(
                    "MISE_CEILING_PATHS",
                    config.parent().ok_or("missing config parent")?,
                ),
        )?;
        let tool = PathBuf::from(tool.trim_end());
        if !tool.is_absolute() {
            return Err(
                "mise did not resolve an absolute Reg interface inventory executable".into(),
            );
        }
        Ok(tool)
    }

    #[derive(clap::Parser)]
    #[command(
        name = "trureturing-fork-scope check",
        infer_long_args = true,
        args_override_self = true
    )]
    struct Arguments {
        /// Path to a linked contribution worktree.
        #[arg(long, default_value = ".")]
        repository: PathBuf,
        /// Protected upstream commit for this contribution.
        #[arg(long = "base", value_name = "REV")]
        revision: String,
        /// Explicit D5/Reg dotted module. May be repeated.
        #[arg(long = "module", value_name = "MODULE")]
        modules: Vec<String>,
    }

    pub fn run(args: impl Iterator<Item = String>) -> Result<()> {
        use clap::Parser;
        let Arguments {
            repository,
            revision,
            modules,
        } = Arguments::parse_from(
            std::iter::once("trureturing-fork-scope check".to_owned()).chain(args),
        );
        env::set_current_dir(repository)?;
        let root = PathBuf::from(git(&["rev-parse", "--show-toplevel"])?).canonicalize()?;
        env::set_current_dir(&root)?;
        let linked = fs::canonicalize(git(&["rev-parse", "--absolute-git-dir"])?)?
            != fs::canonicalize(git(&[
                "rev-parse",
                "--path-format=absolute",
                "--git-common-dir",
            ])?)?;
        let base = git(&[
            "rev-parse",
            "--verify",
            "--end-of-options",
            &format!("{revision}^{{commit}}"),
        ])?;
        let ancestor = Command::new("git")
            .args(["merge-base", "--is-ancestor", &base, "HEAD"])
            .status()?
            .success();
        if !super::allow_contribution(linked, ancestor) {
            return Err(if linked {
                "protected base must be an ancestor of HEAD"
            } else {
                "use a linked worktree; main checkouts may restore the project archive"
            }
            .into());
        }
        let selection = scope(&base, &modules, &root)?;
        let mut roots: BTreeSet<String> = serde_json::from_value(selection["roots"].clone())?;
        let paths: Vec<String> = serde_json::from_value(selection["paths"].clone())?;
        let audit = root.join("Meta/fork-audit");
        if !audit.join("mise.toml").is_file() {
            return Err("missing required fork audit pin".into());
        }
        let dotnet = output(Command::new("sh").args(["-c", "command -v dotnet"]))
            .map_err(|_| "install the .NET SDK selected by the fork's global.json")?;
        let dotnet = Path::new(dotnet.trim_end()).canonicalize()?;
        env::set_var("SCRIBE_DOTNET", dotnet);
        let scratch = tempfile::Builder::new()
            .prefix("lean-fork-check-")
            .tempdir()?;
        let manifest = scratch.path().join("paths.nul");
        {
            let mut file = fs::File::create(&manifest)?;
            for path in &paths {
                file.write_all(path.as_bytes())?;
                file.write_all(&[0])?;
            }
        }
        if paths.iter().any(|path| path.ends_with(".scribe.cs")) {
            execute(Command::new("make").args([
                "emit",
                &format!("BASE={base}"),
                &format!("PATHS={}", manifest.display()),
            ]))?;
            let inputs = root.join("Meta/fork-scribe-inputs");
            let mut reader = if inputs.join("mise.toml").is_file() {
                installed(
                    &inputs,
                    "http:trureturing-scribe-lean-inputs",
                    "trureturing-scribe",
                )
            } else {
                installed(&audit, AUDIT, "trureturing-scribe-fork-audit")
            };
            for module in
                output(reader.args(["lean-inputs", "--paths-from"]).arg(&manifest))?.lines()
            {
                roots.insert(module_path(module)?);
            }
        }
        let mut targets = Vec::new();
        for item in &roots {
            let path = Path::new(item);
            if !path.components().all(|c| matches!(c, Component::Normal(_)))
                || !(path.starts_with("D5") || path.starts_with("Reg"))
                || path.extension() != Some(OsStr::new("lean"))
            {
                return Err(format!("invalid scoped Lean root: {item}").into());
            }
            targets.push(item.strip_suffix(".lean").unwrap().replace('/', "."));
        }
        let targets = targets.join(" ");
        for target in ["lean-report-prepare", "lean-report-scoped"] {
            execute(Command::new("make").args([target, &format!("LEAN_TARGETS={targets}")]))?;
        }
        let baseline = scratch.path().join("baseline");
        for path in &roots {
            let historical = Command::new("git")
                .args(["show", &format!("{base}:{path}")])
                .output()?;
            if historical.status.success() {
                let destination = baseline.join(path);
                fs::create_dir_all(destination.parent().ok_or("missing baseline directory")?)?;
                fs::write(destination, historical.stdout)?;
            }
        }
        let request = scratch.path().join("request.json");
        serde_json::to_writer(
            fs::File::create(&request)?,
            &json!({
                "Report":root.join(".lake/build/stratalint/scoped-lean-report.json"),"Paths":paths,"Roots":roots,"Baseline":baseline
            }),
        )?;
        execute(
            installed(&audit, AUDIT, "trureturing-scribe-fork-audit")
                .arg("fork-audit")
                .arg(request)
                .env(
                    "SCRIBE_LEAN_INTERFACE_INVENTORY",
                    interface_inventory(&root)?,
                ),
        )?;
        println!("FORK_CHECK_OK base={base} targets={targets}");
        Ok(())
    }
}
