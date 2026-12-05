#[cfg_attr(verus_keep_ghost, verifier::external)]
fn transport() -> &'static str {
    include_str!("transport.py")
}

#[cfg(not(verus_keep_ghost))]
pub use native::main;

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::policy::{admits_lane, admits_mathlib, admits_member, lane_shards};
    use serde::Deserialize;
    use std::collections::{BTreeMap, BTreeSet};
    use std::env;
    use std::ffi::OsString;
    use std::io;
    use std::process::{Command, ExitCode};

    const SCHEMA: &str = "lean-module-shards-v1";
    const USAGE: &str =
        "Usage: trureturing-final-report-seed --reader-root DIR --helpers DIR --plan FILE --lane NUMBER";
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    #[derive(Deserialize)]
    struct Plan {
        kind: String,
        schema: String,
        source: String,
        version: String,
        compiler_version: String,
        lanes: Vec<Vec<String>>,
        shards: BTreeMap<String, Shard>,
    }

    #[derive(Deserialize)]
    struct Shard {
        members: Vec<String>,
    }

    fn select(source: &str, lane: usize, plan: Plan) -> Result<BTreeSet<String>> {
        let compiler = format!("lean-modules-{source}");
        if !admits_lane(
            lane,
            plan.lanes.len(),
            plan.kind == "report",
            plan.schema == SCHEMA,
            plan.source == source,
            plan.version == format!("{compiler}-report"),
            plan.compiler_version == compiler,
        ) {
            return Err("report lane differs from the pinned source or plan".into());
        }
        let mut wanted = BTreeSet::new();
        for shard in lane_shards(&plan.lanes, lane).ok_or("report lane is out of bounds")? {
            let row = plan
                .shards
                .get(shard)
                .ok_or("report lane names an absent shard")?;
            wanted.extend(row.members.iter().cloned());
        }
        Ok(wanted)
    }

    #[derive(Deserialize)]
    struct Mathlib {
        revision: String,
        version: String,
    }

    #[derive(Deserialize)]
    struct Member {
        planned: Option<String>,
        current: Option<String>,
        has_report_inputs: bool,
    }

    fn verify_mathlib() -> Result<()> {
        let [planned, actual]: [Mathlib; 2] = serde_json::from_reader(io::stdin().lock())?;
        if !admits_mathlib(
            planned.revision == actual.revision,
            planned.version == actual.version,
        ) {
            return Err("final report plan differs from the pinned mathlib".into());
        }
        Ok(())
    }

    fn verify_targets() -> Result<()> {
        let members: Vec<Member> = serde_json::from_reader(io::stdin().lock())?;
        if !members
            .iter()
            .all(|target| admits_member(target.has_report_inputs, target.current == target.planned))
        {
            return Err("final report inputs differ from the pinned checkout".into());
        }
        Ok(())
    }

    fn execute() -> Result<ExitCode> {
        let args: Vec<OsString> = env::args_os().skip(1).collect();
        match args.as_slice() {
            [flag] if flag == "--help" => println!("{USAGE}"),
            [flag] if flag == "--version" => println!(
                "trureturing-final-report-seed {}",
                env!("CARGO_PKG_VERSION")
            ),
            [flag, source, lane] if flag == "--select" => {
                let source = source.to_str().ok_or("invalid checkout source")?;
                let lane = lane
                    .to_str()
                    .and_then(|value| value.parse().ok())
                    .ok_or("report lane differs from the pinned source or plan")?;
                let plan = serde_json::from_reader(io::stdin().lock())?;
                serde_json::to_writer(io::stdout().lock(), &select(source, lane, plan)?)?;
            }
            [flag] if flag == "--verify-mathlib" => verify_mathlib()?,
            [flag] if flag == "--verify-targets" => verify_targets()?,
            [reader_flag, reader_root, helpers_flag, helpers, plan_flag, plan, lane_flag, lane]
                if reader_flag == "--reader-root"
                    && helpers_flag == "--helpers"
                    && plan_flag == "--plan"
                    && lane_flag == "--lane" =>
            {
                let status = Command::new("python3")
                    .args(["-I", "-B", "-c", super::transport()])
                    .arg(env::current_exe()?)
                    .args([reader_root, helpers, plan, lane])
                    .status()?;
                return Ok(ExitCode::from(
                    status
                        .code()
                        .and_then(|code| u8::try_from(code).ok())
                        .unwrap_or(1),
                ));
            }
            _ => {
                eprintln!("{USAGE}");
                return Ok(ExitCode::from(2));
            }
        }
        Ok(ExitCode::SUCCESS)
    }

    pub fn main() -> ExitCode {
        match execute() {
            Ok(status) => status,
            Err(error) => {
                eprintln!("{error}");
                ExitCode::FAILURE
            }
        }
    }
}
