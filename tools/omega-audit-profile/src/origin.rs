use crate::{policy, Result};
use serde::Deserialize;
use sha2::{Digest, Sha256};
use std::{env, fs, path::Path};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Origin {
    pub(super) repository: String,
    pub(super) sha: String,
    pub(super) run: u64,
    pub(super) attempt: u64,
    pub(super) plan: String,
}

pub(super) fn read_origin(plan: &Path) -> Result<(Origin, u64)> {
    read_origin_for_bytes(plan, &fs::read(plan)?)
}

pub(super) fn read_origin_for_bytes(plan: &Path, bytes: &[u8]) -> Result<(Origin, u64)> {
    let origin_file = plan.with_file_name("origin.json");
    let origin: Origin = serde_json::from_slice(&fs::read(origin_file)?)?;
    let digest = format!("{:x}", Sha256::digest(bytes));
    let run = env::var("GITHUB_RUN_ID")?.parse::<u64>()?;
    let attempt = env::var("GITHUB_RUN_ATTEMPT")?.parse::<u64>()?;
    let artifact = format!("omega-consumer-plan-{}", origin.attempt);
    let matching_plan = origin.plan == digest
        && origin.sha == env::var("GITHUB_SHA")?
        && origin.repository == env::var("GITHUB_REPOSITORY")?
        && origin.run == run;
    if !policy::admit_charge_origin(
        matching_plan,
        artifact == env::var("OMEGA_PLAN_ARTIFACT")?,
        origin.attempt,
        attempt,
    ) {
        return Err("selected Omega plan differs from the artifact, run or commit".into());
    }
    Ok((origin, attempt))
}
