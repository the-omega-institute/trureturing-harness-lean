//! Bind a compiler writer and its retries to one source on protected dev.
use crate::publication_policy::{commit_id, equal_bytes};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost, verus_spec(accept => ensures accept == (
    protected && tip@.len() == 40 && forall|i: int| 0 <= i < tip@.len() ==>
        (('0' as u8) <= (#[trigger] tip@[i]) <= ('9' as u8) || ('a' as u8) <= tip@[i] <= ('f' as u8))
)))]
fn protected_tip(protected: bool, tip: &[u8]) -> bool {
    protected && commit_id(tip)
}

#[cfg_attr(verus_keep_ghost, verus_spec(fits => ensures
    fits == (limit is None || prior as int + length as int <= limit->Some_0 as int)
))]
fn fits_file_limit(prior: u64, length: usize, limit: Option<u64>) -> bool {
    match limit {
        None => true,
        Some(max) => prior <= max && (length as u64) <= max - prior,
    }
}

enum Start {
    Choose,
    Skip,
    Restore,
    Reject,
}

#[cfg_attr(verus_keep_ghost, verus_spec(plan => ensures
    (plan is Restore) == (matching == 1 && !expired),
    (plan is Reject) == (matching > 1 || expired || (matching == 0 && prior_work)),
    (plan is Choose) == (matching == 0 && !expired && !prior_work && workflow@ == tip@),
    (plan is Skip) == (matching == 0 && !expired && !prior_work && workflow@ != tip@)
))]
fn start(matching: usize, expired: bool, prior_work: bool, workflow: &[u8], tip: &[u8]) -> Start {
    if expired || matching > 1 {
        Start::Reject
    } else if matching == 1 {
        Start::Restore
    } else if prior_work {
        Start::Reject
    } else if equal_bytes(workflow, tip) {
        Start::Choose
    } else {
        Start::Skip
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(required => ensures
    required == ((name@ == "pin".spec_bytes() || name@ == "publish / pin".spec_bytes())
        && success && !skipped_without_pin)
))]
fn pin_expected(name: &[u8], success: bool, skipped_without_pin: bool) -> bool {
    success
        && !skipped_without_pin
        && (equal_bytes(name, "pin".as_bytes()) || equal_bytes(name, "publish / pin".as_bytes()))
}

struct Pin<'a> {
    source: &'a str,
    upload: bool,
}

// Only a fresh choice can create an artifact. A saved pin remains authoritative
// even when selection has moved forward since the first attempt.
#[cfg_attr(verus_keep_ghost, verus_spec(pin => ensures
    (pin is Some) == ((plan is Choose && restored is None) || (plan is Restore && restored is Some)),
    pin is Some ==> (
        (pin->Some_0.upload == (plan is Choose))
        && (plan is Choose ==> pin->Some_0.source@ == selected@)
        && (plan is Restore ==> pin->Some_0.source@ == restored->Some_0@)
    )
))]
fn bind<'a>(plan: &Start, selected: &'a str, restored: Option<&'a str>) -> Option<Pin<'a>> {
    match (plan, restored) {
        (Start::Choose, None) => Some(Pin {
            source: selected,
            upload: true,
        }),
        (Start::Restore, Some(source)) => Some(Pin {
            source,
            upload: false,
        }),
        _ => None,
    }
}

enum Decision {
    Publish,
    Published,
    Older,
    Superseded,
    Reject,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Reject) == (source@ != merge_base@ || (marker@.len() > 0 && source@ != marker@
        && status@ != "ahead".spec_bytes() && status@ != "behind".spec_bytes())),
    !(result is Reject) ==> (
        ((result is Superseded) == (source@ != selected@ && source@ != marker@))
        && ((result is Published) == (source@ == marker@))
        && ((result is Older) == (source@ == selected@ && marker@.len() > 0 && source@ != marker@
            && status@ == "behind".spec_bytes()))
        && ((result is Publish) == (source@ == selected@ && source@ != marker@
            && (marker@.len() == 0 || status@ == "ahead".spec_bytes())))
    )
))]
fn decide(
    source: &[u8],
    merge_base: &[u8],
    selected: &[u8],
    marker: &[u8],
    status: &[u8],
) -> Decision {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_strlit("ahead");
        reveal_strlit("behind");
        assert("ahead".is_ascii());
        assert("behind".is_ascii());
        vstd::string::is_ascii_spec_bytes("ahead");
        vstd::string::is_ascii_spec_bytes("behind");
        assert("ahead".spec_bytes().len() != "behind".spec_bytes().len());
    }
    if !equal_bytes(source, merge_base) {
        return Decision::Reject;
    }
    if equal_bytes(source, marker) {
        return Decision::Published;
    }
    let behind = !marker.is_empty() && equal_bytes(status, "behind".as_bytes());
    if !marker.is_empty() && !behind && !equal_bytes(status, "ahead".as_bytes()) {
        return Decision::Reject;
    }
    if !equal_bytes(source, selected) {
        Decision::Superseded
    } else if behind {
        Decision::Older
    } else {
        Decision::Publish
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{Decision, Pin, Start, bind, decide, pin_expected, protected_tip, start};
    use crate::module_promotion::runtime::Scratch;
    use crate::publication_policy::commit_id;
    use serde_json::Value;

    use std::{
        env, fs,
        io::Write,
        os::unix::fs::{DirBuilderExt, OpenOptionsExt},
        path::{Path, PathBuf},
        process::ExitCode,
    };
    pub(crate) type PinResult<T> = Result<T, Box<dyn std::error::Error>>;
    pub(crate) trait Reads {
        fn api(&self, endpoint: &str) -> PinResult<Value>;
        fn optional(&self, endpoint: &str) -> PinResult<Option<Value>>;
        fn pages(&self, endpoint: &str) -> PinResult<Vec<Value>>;
        fn asset(&self, id: u64) -> PinResult<Vec<u8>>;
        fn history(&self, tip: &str, marker: Option<&str>) -> PinResult<Vec<String>>;
        fn download(&self, run: &str, name: &str, destination: &Path) -> PinResult<()>;
    }

    struct Run<'a> {
        id: &'a str,
        retry: bool,
        workflow: &'a str,
        preferred: Option<&'a str>,
        temp: &'a Path,
        output: &'a Path,
    }

    fn prior_work(reads: &impl Reads, run: &str) -> PinResult<bool> {
        let endpoint = format!("actions/runs/{run}/jobs?filter=all&per_page=100");
        for page in reads.pages(&endpoint)? {
            for job in page["jobs"].as_array().ok_or("missing run jobs")? {
                let skipped = job["steps"].as_array().is_some_and(|steps| {
                    steps.iter().any(|step| {
                        step["name"] == "Record superseded compiler workflow"
                            && step["conclusion"] == "success"
                    })
                });
                if pin_expected(
                    job["name"].as_str().ok_or("missing job name")?.as_bytes(),
                    job["conclusion"] == "success",
                    skipped,
                ) {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    pub(crate) fn dev_tip(reads: &impl Reads) -> PinResult<String> {
        let branch = reads.api("branches/dev")?;
        let tip = branch["commit"]["sha"]
            .as_str()
            .ok_or("missing dev commit")?;
        if !protected_tip(branch["protected"] == true, tip.as_bytes()) {
            return Err("expected the protected dev tip".into());
        }
        Ok(tip.to_owned())
    }

    fn plan(reads: &impl Reads, run: &Run<'_>, name: &str) -> PinResult<(Start, String)> {
        let mut any = false;
        let mut matching = 0;
        let mut expired = false;
        if run.retry {
            let path = format!("actions/runs/{}/artifacts?per_page=100", run.id);
            for page in reads.pages(&path)? {
                for item in page["artifacts"].as_array().ok_or("missing artifacts")? {
                    any = true;
                    if item["name"].as_str().ok_or("missing artifact name")? == name {
                        matching += 1;
                        expired |= item["expired"].as_bool().ok_or("missing pin expiry")?;
                    }
                }
            }
        }
        let tip = dev_tip(reads)?;
        let work = run.retry && (any || prior_work(reads, run.id)?);
        Ok((
            start(
                matching,
                expired,
                work,
                run.workflow.as_bytes(),
                tip.as_bytes(),
            ),
            tip,
        ))
    }

    fn restore(reads: &impl Reads, run: &Run<'_>, name: &str) -> PinResult<String> {
        let dir = Scratch::named(run.temp, "compiler-source")?;
        reads.download(run.id, name, &dir.0)?;
        let file = dir.0.join("source");
        if !fs::symlink_metadata(&file)?.is_file() {
            return Err("missing regular source pin".into());
        }
        Ok(fs::read_to_string(file)?.trim().to_owned())
    }

    // Exceeding RLIMIT_FSIZE can terminate the process before write_all
    // returns an error, leaving a partial Actions field or source pin.
    pub(crate) fn check_size(prior: u64, data: &str) -> std::io::Result<()> {
        use rustix::process::{Resource, getrlimit};
        if !super::fits_file_limit(prior, data.len(), getrlimit(Resource::Fsize).current) {
            return Err(std::io::ErrorKind::FileTooLarge.into());
        }
        Ok(())
    }

    // The runner consumes the step's command file even after a failed step.
    // Keep any earlier outputs and retract an incomplete set of pin fields.
    pub(crate) fn append(output: &mut fs::File, fields: &str) -> std::io::Result<()> {
        let prior = output.metadata()?.len();
        check_size(prior, fields)?;
        if let Err(error) = output.write_all(fields.as_bytes()) {
            output.set_len(prior)?;
            return Err(error);
        }
        Ok(())
    }

    fn emit(run: &Run<'_>, source: Option<&str>, fields: &str) -> PinResult<()> {
        let mut output = fs::OpenOptions::new().append(true).open(run.output)?;
        let Some(source) = source else {
            append(&mut output, fields)?;
            return Ok(());
        };
        let line = format!("{source}\n");
        check_size(0, &line)?;
        let dir = run.temp.join("pin");
        match fs::DirBuilder::new().mode(0o700).create(&dir) {
            Ok(()) => (),
            Err(e)
                if e.kind() == std::io::ErrorKind::AlreadyExists
                    && fs::symlink_metadata(&dir)?.is_dir() =>
            {
                ()
            }
            Err(e) => return Err(e.into()),
        }
        let file = dir.join("source");
        let mut target = fs::OpenOptions::new()
            .create_new(true)
            .write(true)
            .mode(0o600)
            .open(&file)?;
        if let Err(error) = target
            .write_all(line.as_bytes())
            .and_then(|()| append(&mut output, fields))
        {
            fs::remove_file(file)?;
            return Err(error.into());
        }
        Ok(())
    }

    fn pin(reads: &impl Reads, run: &Run<'_>) -> PinResult<()> {
        let name = format!("generation-pin-{}", run.id);
        let (plan, tip) = plan(reads, run, &name)?;
        match plan {
            Start::Choose | Start::Restore => (),
            Start::Skip => {
                return emit(
                    run,
                    None,
                    "source=\nupload=false\nsuperseded=true\nskipped_unpinned=true\n",
                );
            }
            Start::Reject => return Err("missing, expired or duplicate compiler source pin".into()),
        };
        let (marker, selected) = crate::pin_selection::runtime::select(reads, &tip, run.preferred)?;
        let prior = if matches!(plan, Start::Restore) {
            Some(restore(reads, run, &name)?)
        } else {
            None
        };
        let Pin { source, upload } =
            bind(&plan, &selected, prior.as_deref()).ok_or("inconsistent compiler pin")?;
        if !commit_id(source.as_bytes()) {
            return Err("invalid pinned commit".into());
        }
        let mut base = tip;
        if source != base {
            let compare = reads.api(&format!("compare/{source}...{base}?per_page=1"))?;
            base = compare["merge_base_commit"]["sha"]
                .as_str()
                .ok_or("missing merge base")?
                .to_owned();
        }
        let marker = marker.as_deref().unwrap_or("");
        let mut status = String::new();
        if source == base && !marker.is_empty() && source != marker {
            let compare = reads.api(&format!("compare/{marker}...{source}?per_page=1"))?;
            status = compare["status"]
                .as_str()
                .ok_or("missing compiler history status")?
                .to_owned();
        }
        let extra = match decide(
            source.as_bytes(),
            base.as_bytes(),
            selected.as_bytes(),
            marker.as_bytes(),
            status.as_bytes(),
        ) {
            Decision::Publish => "",
            Decision::Published => "already_published=true\n",
            Decision::Older => "superseded=true\n",
            Decision::Superseded => {
                return emit(run, None, "source=\nupload=false\nsuperseded=true\n");
            }
            Decision::Reject => {
                return Err("compiler pin is outside the protected publication history".into());
            }
        };
        emit(
            run,
            Some(source),
            &format!("source={source}\nupload={upload}\n{extra}"),
        )
    }

    fn execute() -> PinResult<()> {
        let temp = PathBuf::from(env::var_os("RUNNER_TEMP").ok_or("missing RUNNER_TEMP")?);
        let output = PathBuf::from(env::var_os("GITHUB_OUTPUT").ok_or("missing GITHUB_OUTPUT")?);
        let id = env::var("GITHUB_RUN_ID")?;
        let attempt = env::var("GITHUB_RUN_ATTEMPT")?.parse::<u64>()?;
        if !id.bytes().all(|b| b.is_ascii_digit())
            || id.parse::<u64>()? == 0
            || attempt == 0
            || !temp.is_absolute()
            || !output.is_absolute()
        {
            return Err("invalid compiler workflow environment".into());
        }
        let reads = crate::pin_transport::runtime::Github::new(
            &env::var("GITHUB_REPOSITORY")?,
            &env::var("GITHUB_SERVER_URL")?,
            &temp,
        );
        let preferred = env::var_os("COMPILER_RESUME_SOURCE");
        let preferred = preferred
            .as_deref()
            .map(|v| v.to_str().ok_or("invalid compiler resume source"))
            .transpose()?;
        let run = Run {
            id: &id,
            retry: attempt > 1,
            workflow: &env::var("GITHUB_WORKFLOW_SHA")?,
            preferred,
            temp: &temp,
            output: &output,
        };
        pin(&reads, &run)
    }

    pub(crate) fn run() -> ExitCode {
        match execute() {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                let _ = writeln!(std::io::stderr(), "{e}");
                ExitCode::FAILURE
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;

        const TIP: &str = "1111111111111111111111111111111111111111";
        const OLD: &str = "2222222222222222222222222222222222222222";

        #[derive(Default)]
        struct RunLog {
            artifacts: Vec<Value>,
            jobs: Vec<Value>,
            saved: Option<&'static str>,
            base: Option<&'static str>,
        }

        impl Reads for RunLog {
            fn api(&self, endpoint: &str) -> PinResult<Value> {
                match endpoint {
                    "branches/dev" => Ok(json!({"protected":true,"commit":{"sha":TIP}})),
                    "git/matching-refs/heads/lean-modules-published" => Ok(json!([])),
                    _ => {
                        assert_eq!(endpoint, format!("compare/{OLD}...{TIP}?per_page=1"));
                        Ok(json!({"merge_base_commit":{"sha":self.base.unwrap()}}))
                    }
                }
            }

            fn pages(&self, endpoint: &str) -> PinResult<Vec<Value>> {
                match endpoint {
                    "actions/runs/45/artifacts?per_page=100" => Ok(self.artifacts.clone()),
                    "actions/runs/45/jobs?filter=all&per_page=100" => Ok(self.jobs.clone()),
                    "git/matching-refs/tags/lean-modules-?per_page=100" => Ok(vec![json!([])]),
                    _ => panic!("unexpected request to {endpoint}"),
                }
            }

            fn download(&self, run: &str, name: &str, dir: &Path) -> PinResult<()> {
                assert_eq!((run, name), ("45", "generation-pin-45"));
                fs::write(dir.join("source"), self.saved.unwrap())?;
                Ok(())
            }

            fn history(&self, _: &str, _: Option<&str>) -> PinResult<Vec<String>> {
                unreachable!()
            }
            fn asset(&self, _: u64) -> PinResult<Vec<u8>> {
                unreachable!()
            }
            fn optional(&self, _: &str) -> PinResult<Option<Value>> {
                unreachable!()
            }
        }

        fn recorded() -> Value {
            json!({"artifacts":[{"name":"generation-pin-45","expired":false}]})
        }

        fn sandbox() -> Scratch {
            let dir = Scratch::named(
                &env::temp_dir(),
                &format!("test-pin-{}", uuid::Uuid::new_v4()),
            )
            .unwrap();
            fs::write(dir.0.join("outputs"), "earlier=kept\n").unwrap();
            dir
        }

        fn retry<'a>(dir: &'a Scratch, output: &'a Path) -> Run<'a> {
            Run {
                id: "45",
                retry: true,
                workflow: OLD,
                preferred: None,
                temp: &dir.0,
                output,
            }
        }

        #[test]
        fn successful_pin_requires_a_unique_live_artifact_across_pages() {
            let dir = sandbox();
            let output = dir.0.join("outputs");
            let run = retry(&dir, &output);
            let done = json!({"jobs":[{"name":"publish / pin","conclusion":"success"}]});
            let mut reads = RunLog {
                jobs: vec![json!({"jobs":[]}), done],
                ..Default::default()
            };
            for artifacts in [
                vec![],
                vec![recorded(), recorded()],
                vec![json!({"artifacts":[{"name":"generation-pin-45","expired":true}]})],
                vec![json!({"artifacts":[{"name":"plan"}]})],
            ] {
                reads.artifacts = artifacts;
                assert!(pin(&reads, &run).is_err());
                assert!(!dir.0.join("pin/source").exists());
                assert_eq!(fs::read_to_string(&output).unwrap(), "earlier=kept\n");
            }
            reads.artifacts = vec![json!({"artifacts":[]}), recorded()];
            reads.saved = Some(TIP);
            pin(&reads, &run).unwrap();
            assert_eq!(
                fs::read_to_string(&output).unwrap(),
                format!("earlier=kept\nsource={TIP}\nupload=false\n")
            );
            assert_eq!(
                fs::read_to_string(dir.0.join("pin/source")).unwrap(),
                format!("{TIP}\n")
            );
        }

        #[test]
        fn skipped_workflow_and_stale_retry_are_distinct() {
            let dir = sandbox();
            let output = dir.0.join("outputs");
            let run = retry(&dir, &output);
            let mut reads = RunLog {
                jobs: vec![
                    json!({"jobs":[{"name":"pin","conclusion":"success","steps":[
                {"name":"Record superseded compiler workflow","conclusion":"success"}]}]}),
                ],
                ..Default::default()
            };
            pin(&reads, &run).unwrap();
            assert_eq!(
                fs::read_to_string(&output).unwrap(),
                "earlier=kept\nsource=\nupload=false\nsuperseded=true\nskipped_unpinned=true\n"
            );
            fs::write(&output, "").unwrap();
            reads.artifacts = vec![recorded()];
            reads.saved = Some("invalid");
            assert!(pin(&reads, &run).is_err());
            reads.saved = Some(OLD);
            reads.base = Some(TIP);
            assert!(pin(&reads, &run).is_err());
            assert!(fs::read(&output).unwrap().is_empty());
            reads.base = Some(OLD);
            pin(&reads, &run).unwrap();
            assert_eq!(
                fs::read_to_string(&output).unwrap(),
                "source=\nupload=false\nsuperseded=true\n"
            );
            assert!(!dir.0.join("pin/source").exists());
            assert_eq!(fs::read_dir(&dir.0).unwrap().count(), 1);
        }

        #[test]
        fn fresh_pin_refuses_to_overwrite_and_recovers() {
            let dir = sandbox();
            let output = dir.0.join("outputs");
            let run = Run {
                workflow: TIP,
                retry: false,
                ..retry(&dir, &output)
            };
            let reads = RunLog::default();
            fs::create_dir(dir.0.join("pin")).unwrap();
            let path = dir.0.join("pin/source");
            fs::write(&path, "existing").unwrap();
            assert!(pin(&reads, &run).is_err());
            assert_eq!(fs::read_to_string(&path).unwrap(), "existing");
            fs::remove_file(&path).unwrap();
            pin(&reads, &run).unwrap();
            assert_eq!(fs::read_to_string(&path).unwrap(), format!("{TIP}\n"));
            assert_eq!(
                fs::read_to_string(&output).unwrap(),
                format!("earlier=kept\nsource={TIP}\nupload=true\n")
            );
        }

        #[test]
        fn history_precedes_supersession_and_publication() {
            let tip = TIP.as_bytes();
            let old = OLD.as_bytes();
            assert!(matches!(decide(old, tip, tip, old, b""), Decision::Reject));
            assert!(matches!(
                decide(old, old, tip, tip, b"diverged"),
                Decision::Reject
            ));
            assert!(matches!(
                decide(old, old, tip, old, b""),
                Decision::Published
            ));
            assert!(matches!(
                decide(old, old, old, tip, b"behind"),
                Decision::Older
            ));
            assert!(matches!(
                decide(tip, tip, tip, old, b"ahead"),
                Decision::Publish
            ));
        }
    }
}
