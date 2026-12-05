//! Admission for the four operations on a compiler worker's progress archive.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub enum Restore {
    Refuse,
    Skip,
    CheckArchive,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Restore::Refuse) == !identity,
    (result == Restore::Skip) == (identity && !seeds),
    (result == Restore::CheckArchive) == (identity && seeds),
))]
pub fn source(identity: bool, seeds: bool) -> Restore {
    if !identity {
        Restore::Refuse
    } else if !seeds {
        Restore::Skip
    } else {
        Restore::CheckArchive
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (digest && actual > 0 && actual == expected)))]
pub fn admit(digest: bool, actual: u64, expected: u64) -> bool {
    digest && actual > 0 && actual == expected
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (changed && members > 0 && newest <= trace)))]
pub fn complete(changed: bool, members: usize, newest: i64, trace: i64) -> bool {
    changed && members > 0 && newest <= trace
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::{Restore, admit, complete, source};
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::collections::{BTreeMap, BTreeSet};
    use std::ffi::OsString;
    use std::io::{self, BufRead};
    use std::os::unix::process::CommandExt;
    use std::process::{Command, ExitCode};
    use std::{env, error::Error};

    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    #[derive(Deserialize)]
    struct Group {
        previous: Option<(u64, u64, i64)>,
        current: (u64, u64, i64),
        products: BTreeMap<String, i64>,
    }

    fn select(rows: impl BufRead, probe: bool) -> Result<ExitCode> {
        let mut files = BTreeSet::new();
        let mut groups = 0;
        for line in rows.lines() {
            let row: Group = serde_json::from_str(&line?)?;
            let newest = row.products.values().copied().max().unwrap_or(i64::MIN);
            if complete(
                row.previous != Some(row.current),
                row.products.len(),
                newest,
                row.current.2,
            ) {
                if probe {
                    return Ok(ExitCode::SUCCESS);
                }
                groups += 1;
                files.extend(row.products.into_keys());
            }
        }
        if probe {
            return Ok(ExitCode::FAILURE);
        }
        println!("{}", json!({"groups":groups, "paths":files}));
        Ok(ExitCode::SUCCESS)
    }

    fn identity(keys: &[&str]) -> Result<Value> {
        let mut values = BTreeMap::new();
        for key in keys {
            values.insert(key, env::var(key)?);
        }
        Ok(serde_json::to_value(values)?)
    }

    fn observe(action: &str) -> Result<ExitCode> {
        let input = io::stdin().lock();
        if matches!(action, "changed" | "save") {
            return select(input, action == "changed");
        }
        let value: Value = serde_json::from_reader(input)?;
        match action {
            "restore" => {
                let current = identity(&[
                    "GITHUB_REPOSITORY",
                    "GITHUB_REF",
                    "GITHUB_SHA",
                    "GITHUB_RUN_ID",
                    "RUNNER_OS",
                    "RUNNER_ARCH",
                ])?;
                let seeds = identity(&["PROJECT_SEED", "DEPENDENCY_SEED"])?;
                match source(value["identity"] == current, value["seeds"] == seeds) {
                    Restore::Refuse => {
                        return Err(
                            "report preparation checkpoint has a different source, run or platform"
                                .into(),
                        );
                    }
                    Restore::Skip => println!("skip"),
                    Restore::CheckArchive => println!("check"),
                }
            }
            "install" => {
                let expected = value["record"]["files"]
                    .as_u64()
                    .ok_or("invalid checkpoint file count")?;
                let actual = value["actual"]
                    .as_u64()
                    .ok_or("invalid extracted file count")?;
                let observed = value["sha256"].as_str().ok_or("missing observed digest")?;
                if !admit(
                    value["record"]["sha256"].as_str() == Some(observed),
                    actual,
                    expected,
                ) {
                    return Err("incomplete or damaged report preparation checkpoint".into());
                }
            }
            _ => return Err("unknown progress observation".into()),
        }
        Ok(ExitCode::SUCCESS)
    }

    pub fn run(args: &[OsString]) -> ExitCode {
        let result = match args {
            [flag, action] if flag == "--compiler-progress-observation" => {
                observe(action.to_str().unwrap_or_default())
            }
            [flag, action, root, directory]
                if flag == "compiler-progress"
                    && matches!(
                        action.to_str(),
                        Some("mark" | "changed" | "save" | "restore")
                    ) =>
            {
                env::current_exe().map_err(Into::into).and_then(|binary| {
                    Err(Command::new("python3")
                        .args(["-I", "-B", "-c", include_str!("progress.py")])
                        .arg(binary)
                        .arg(action)
                        .arg(root)
                        .arg(directory)
                        .exec()
                        .into())
                })
            }
            _ => {
                eprintln!("usage: compiler-progress mark|changed|save|restore ROOT DIRECTORY");
                return ExitCode::from(2);
            }
        };
        result.unwrap_or_else(|error| {
            eprintln!("{error}");
            ExitCode::FAILURE
        })
    }
}
