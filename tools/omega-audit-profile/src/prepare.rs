use crate::{
    charge::Named,
    origin::{read_origin, Origin},
    policy, Result,
};
use serde::Deserialize;
use serde_json::json;
use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsString,
    fs,
    io::{self, ErrorKind, Write},
    path::{Path, PathBuf},
    process::{Command, Output, Stdio},
};

#[derive(Deserialize)]
struct Worker {
    wave: u32,
    #[serde(default)]
    audit_stage: u32,
    #[serde(default)]
    deferred: bool,
    seconds: u32,
}

type Phase = (u32, u32);
type Workers = BTreeMap<String, Named<Worker>>;

impl Worker {
    fn phase(&self) -> Phase {
        (
            self.wave,
            policy::worker_stage(self.deferred, self.audit_stage),
        )
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Usage {
    batch: String,
    limit: u32,
    remaining: u32,
    repository: String,
    sha: String,
    run: u64,
    plan: String,
    plan_attempt: u64,
    attempt: u64,
}

fn usage_files(directory: &Path) -> Result<BTreeMap<String, PathBuf>> {
    let entries = match fs::read_dir(directory) {
        Ok(entries) => entries,
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(BTreeMap::new()),
        Err(e) => return Err(e.into()),
    };
    let mut files = BTreeMap::new();
    for entry in entries {
        let entry = entry?;
        if !entry.path().is_dir() {
            continue;
        }
        let receipt = entry.path().join("usage.json");
        if receipt.try_exists()? {
            let name = entry
                .file_name()
                .into_string()
                .map_err(|_| "invalid usage directory")?;
            files.insert(name, receipt);
        }
    }
    Ok(files)
}

type Allocate<'a> = dyn FnMut(&mut Command, &[u8]) -> io::Result<Output> + 'a;

fn invoke(command: &mut Command, input: &[u8]) -> io::Result<Output> {
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let sent = child
        .stdin
        .take()
        .ok_or_else(|| io::Error::other("missing chrono-ci stdin"))
        .and_then(|mut pipe| pipe.write_all(input));
    let result = child.wait_with_output()?;
    sent?;
    Ok(result)
}

fn phase_shares<'a>(
    workers: &'a Workers,
    phase: Phase,
    balance: u32,
    allocate: &mut Allocate<'_>,
) -> Result<BTreeMap<&'a str, u32>> {
    let reserved: Vec<_> = workers
        .iter()
        .filter(|(_, Named(w))| w.wave == phase.0 && w.phase() >= phase)
        .collect();
    let weights: Vec<_> = reserved
        .iter()
        .map(|(_, Named(worker))| worker.seconds)
        .collect();
    let request = serde_json::to_vec(&json!({"seconds": balance, "weights": weights}))?;
    let result = allocate(
        Command::new("chrono-ci").arg("allocate-weighted-seconds"),
        &request,
    )?;
    if !result.status.success() {
        return Err("Omega compute allowance exhausted before the next wave".into());
    }
    let shares: Vec<u32> = serde_json::from_slice(&result.stdout)?;
    if shares.len() != reserved.len()
        || shares.contains(&0)
        || shares.iter().try_fold(0u32, |sum, s| sum.checked_add(*s)) != Some(balance)
    {
        return Err("invalid weighted allowance response".into());
    }
    Ok(reserved
        .into_iter()
        .zip(shares)
        .filter(|((_, Named(w)), _)| w.phase() == phase)
        .map(|((id, _), share)| (id.as_str(), share))
        .collect())
}

fn replay(
    workers: &Workers,
    origin: &Origin,
    current_attempt: u64,
    directory: &Path,
    before: Option<Phase>,
    allocate: &mut Allocate<'_>,
) -> Result<u32> {
    let mut balance = workers
        .values()
        .try_fold(0u32, |sum, Named(w)| sum.checked_add(w.seconds))
        .filter(|total| (1..=7200).contains(total))
        .ok_or("invalid Omega plan compute allowance")?;
    let earlier: BTreeMap<_, _> = workers
        .iter()
        .filter(|(_, Named(w))| before.is_none_or(|phase| w.phase() < phase))
        .collect();
    let receipts = usage_files(directory)?;
    if !receipts.keys().eq(earlier.keys().copied()) {
        return Err("missing or unexpected Omega compute charges".into());
    }
    let phases: BTreeSet<_> = earlier
        .values()
        .map(|Named(worker)| worker.phase())
        .collect();
    for prior in phases {
        // Every peer receives its share of the same pre-phase balance.
        for (id, limit) in phase_shares(workers, prior, balance, allocate)? {
            let Named(usage): Named<Usage> = serde_json::from_slice(&fs::read(&receipts[id])?)?;
            let matching = usage.batch == id
                && usage.limit == limit
                && usage.repository == origin.repository
                && usage.sha == origin.sha
                && usage.plan == origin.plan
                && usage.run == origin.run
                && usage.plan_attempt == origin.attempt;
            balance = policy::settle_usage(
                balance,
                limit,
                usage.remaining,
                matching,
                origin.attempt,
                usage.attempt,
                current_attempt,
            )
            .ok_or_else(|| format!("invalid Omega compute charge for {id}"))?;
        }
    }
    Ok(balance)
}

pub(super) fn run(args: &[OsString]) -> Result<()> {
    let [plan, batch, directory] = args else {
        return Err("expected prepare-allowance PLAN BATCH USAGE_DIRECTORY".into());
    };
    let batch = batch.to_str().ok_or("invalid batch identifier")?;
    let plan = Path::new(plan);
    report(
        plan,
        Some(batch),
        Path::new(directory),
        read_origin(plan)?,
        &mut invoke,
        io::stdout(),
    )
}

pub(super) fn final_balance(args: &[OsString]) -> Result<()> {
    let [plan, directory] = args else {
        return Err("expected final-balance PLAN PARTS_DIRECTORY".into());
    };
    let plan = Path::new(plan);
    report(
        plan,
        None,
        Path::new(directory),
        read_origin(plan)?,
        &mut invoke,
        io::stdout(),
    )
}

fn report(
    plan: &Path,
    batch: Option<&str>,
    directory: &Path,
    (origin, attempt): (Origin, u64),
    allocate: &mut Allocate<'_>,
    mut output: impl Write,
) -> Result<()> {
    let workers: Workers = serde_json::from_slice(&fs::read(plan.with_file_name("workers.json"))?)?;
    let amount = if let Some(batch) = batch {
        let Named(worker) = workers.get(batch).ok_or("unknown Omega batch")?;
        let phase = worker.phase();
        let balance = replay(&workers, &origin, attempt, directory, Some(phase), allocate)?;
        let shares = phase_shares(&workers, phase, balance, allocate)?;
        *shares.get(batch).ok_or("missing Omega batch allowance")?
    } else {
        replay(&workers, &origin, attempt, directory, None, allocate)?
    };
    writeln!(output, "{amount}")?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::Value;
    use std::os::unix::process::ExitStatusExt;
    use std::process::ExitStatus;

    struct Plan(tempfile::TempDir);

    // Expected requests and replies are fixed independently of the replay logic.
    type Step = (u32, &'static [u32], &'static str);

    fn origin() -> Origin {
        Origin {
            repository: "owner/repo".into(),
            sha: "a".repeat(40),
            plan: "b".repeat(64),
            run: 641,
            attempt: 2,
        }
    }

    fn receipt(batch: &str, limit: u32, remaining: u32) -> Value {
        json!({
            "repository":"owner/repo", "sha":"a".repeat(40), "plan":"b".repeat(64),
            "run":641, "plan_attempt":2, "attempt":2, "batch":batch,
            "limit":limit, "remaining":remaining
        })
    }

    impl Plan {
        fn new(workers: Value) -> Self {
            let dir = tempfile::tempdir().unwrap();
            fs::write(dir.path().join("workers.json"), workers.to_string()).unwrap();
            Self(dir)
        }

        fn put(&self, batch: &str, record: Value) {
            let dir = self.0.path().join("parts").join(batch);
            fs::create_dir_all(&dir).unwrap();
            fs::write(dir.join("usage.json"), record.to_string()).unwrap();
        }

        fn observe(
            &self,
            batch: Option<&str>,
            attempt: u64,
            allocate: &mut Allocate<'_>,
        ) -> Result<String> {
            let mut output = Vec::new();
            let result = report(
                &self.0.path().join("plan.json"),
                batch,
                &self.0.path().join("parts"),
                (origin(), attempt),
                allocate,
                &mut output,
            );
            if result.is_err() {
                assert!(output.is_empty(), "an unverified balance was published");
            }
            result?;
            Ok(String::from_utf8(output)?)
        }

        fn check(
            &self,
            batch: Option<&str>,
            attempt: u64,
            steps: &[Step],
            expected: std::result::Result<&str, &str>,
        ) {
            let mut calls = steps.iter();
            let result = self.observe(batch, attempt, &mut |command, input| {
                let (seconds, weights, reply) =
                    calls.next().expect("unexpected weighted allocation");
                assert_eq!(command.get_program(), "chrono-ci");
                assert_eq!(
                    command.get_args().collect::<Vec<_>>(),
                    ["allocate-weighted-seconds"]
                );
                assert_eq!(
                    serde_json::from_slice::<Value>(input).unwrap(),
                    json!({"seconds":seconds,"weights":weights})
                );
                // Chrono cannot give a positive share to every reserved batch at zero.
                Ok(Output {
                    status: ExitStatus::from_raw(if *seconds == 0 { 1 << 8 } else { 0 }),
                    stdout: reply.as_bytes().to_vec(),
                    stderr: if *seconds == 0 {
                        b"insufficient allowance".to_vec()
                    } else {
                        vec![]
                    },
                })
            });
            assert_eq!(calls.len(), 0, "missing allocation request");
            match expected {
                Ok(text) => assert_eq!(result.unwrap(), text),
                Err(reason) => {
                    let error = result.unwrap_err().to_string();
                    assert!(error.contains(reason), "{error}");
                }
            }
        }
    }

    #[test]
    fn peers_borrow_the_whole_budget_and_return_only_unused_seconds() {
        let plan = Plan::new(json!({
            "0-0":{"wave":0,"seconds":233}, "0-1":{"wave":0,"seconds":221},
            "0-2":{"wave":0,"seconds":127}, "0-3":{"wave":0,"seconds":96},
            "0-4":{"wave":0,"seconds":92}, "0-5":{"wave":0,"seconds":85},
            "1-0":{"wave":1,"seconds":2825}, "2-0":{"wave":2,"seconds":3505}
        }));
        let first: Step = (
            7184,
            &[233, 221, 127, 96, 92, 85],
            "[1960,1859,1068,808,773,716]",
        );
        plan.check(Some("0-4"), 2, &[first], Ok("773\n"));
        for (batch, limit, remaining) in [
            ("0-0", 1960, 1707),
            ("0-1", 1859, 1618),
            ("0-2", 1068, 921),
            ("0-3", 808, 692),
            ("0-4", 773, 661),
            ("0-5", 716, 611),
        ] {
            plan.put(batch, receipt(batch, limit, remaining));
        }
        let second: Step = (6210, &[2825], "[6210]");
        plan.check(Some("1-0"), 2, &[first, second], Ok("6210\n"));
        plan.put("1-0", receipt("1-0", 6210, 0));
        plan.check(
            Some("2-0"),
            2,
            &[first, second, (0, &[3505], "[3505]")],
            Err("exhausted"),
        );
    }

    #[test]
    fn deferred_worker_keeps_peer_limits_and_only_spends_the_retry_surplus() {
        let mut workers = json!({
            "0-0":{"wave":0,"seconds":1540}, "0-1":{"wave":0,"seconds":1540},
            "0-2":{"wave":0,"seconds":599}, "1-0":{"wave":1,"seconds":599},
            "1-1":{"wave":1,"seconds":599}, "2-0":{"wave":2,"seconds":1540,"deferred":true},
            "2-1":{"wave":2,"seconds":600}
        });
        let peers: Step = (7017, &[1540, 1540, 599], "[2937,2937,1143]");
        let simultaneous = Plan::new(workers.clone());
        workers["0-0"]["deferred"] = json!(true);
        let plan = Plan::new(workers);
        for setup in [&simultaneous, &plan] {
            setup.check(Some("0-1"), 2, &[peers], Ok("2937\n"));
            setup.check(Some("0-2"), 2, &[peers], Ok("1143\n"));
        }
        plan.put("0-1", receipt("0-1", 2937, 2669));
        plan.check(Some("0-0"), 3, &[], Err("missing or unexpected"));
        plan.check(Some("0-2"), 3, &[], Err("missing or unexpected"));
        plan.put("0-2", receipt("0-2", 1143, 937));
        let tail: Step = (6543, &[1540], "[6543]");
        plan.check(Some("0-0"), 3, &[peers, tail], Ok("6543\n"));
        let mut retried = receipt("0-0", 6543, 3543);
        retried["attempt"] = json!(3);
        plan.put("0-0", retried);
        let next: Step = (3543, &[599, 599], "[1771,1772]");
        plan.check(Some("1-0"), 3, &[peers, tail, next], Ok("1771\n"));
        plan.check(Some("1-1"), 3, &[peers, tail, next], Ok("1772\n"));
    }

    #[test]
    fn audit_stages_reserve_later_weights_and_final_requires_the_last_charge() {
        let plan = Plan::new(json!({
            "2-0":{"wave":2,"seconds":42}, "2-1":{"wave":2,"seconds":2558,"audit_stage":1},
            "2-2":{"wave":2,"seconds":43}, "2-3":{"wave":2,"seconds":4557,"audit_stage":2}
        }));
        let peers: Step = (7200, &[42, 2558, 43, 4557], "[42,2558,43,4557]");
        let audit: Step = (7160, &[2558, 4557], "[2574,4586]");
        let last: Step = (7060, &[4557], "[7060]");
        plan.put("2-0", receipt("2-0", 42, 22));
        plan.put("2-2", receipt("2-2", 43, 23));
        plan.check(Some("2-1"), 2, &[peers, audit], Ok("2574\n"));
        plan.put("2-1", receipt("2-1", 2574, 2474));
        plan.check(Some("2-3"), 2, &[peers, audit, last], Ok("7060\n"));
        plan.check(None, 2, &[], Err("missing or unexpected"));
        for (remaining, expected) in [(0, "0\n"), (17, "17\n")] {
            plan.put("2-3", receipt("2-3", 7060, remaining));
            plan.check(None, 2, &[peers, audit, last], Ok(expected));
        }
        plan.put("2-3", receipt("2-3", 7059, 0));
        plan.check(
            None,
            2,
            &[peers, audit, last],
            Err("invalid Omega compute charge for 2-3"),
        );
    }

    #[test]
    fn charge_keeps_chrono_whole_seconds_and_replays_them_across_attempts() {
        use std::ffi::OsStr;
        let plan = Plan::new(json!({
            "0-0":{"wave":0,"seconds":50}, "1-0":{"wave":1,"seconds":50}
        }));
        let root = plan.0.path();
        let timer = root.join("remaining seconds");
        let limit = root.join("allocation");
        let destination = root.join("parts/0-0/usage.json");
        fs::create_dir_all(destination.parent().unwrap()).unwrap();
        fs::write(&timer, "61.8").unwrap();
        fs::write(&limit, "100").unwrap();

        // Chrono reads the timer and floors the value. Omega records its response.
        crate::charge::record_usage(
            (origin(), 3),
            "0-0",
            &timer,
            &limit,
            &destination,
            |command| {
                assert_eq!(command.get_program(), "chrono-ci");
                assert_eq!(
                    command.get_args().collect::<Vec<_>>(),
                    [
                        OsStr::new("budget-seconds"),
                        OsStr::new("charge"),
                        timer.as_os_str(),
                        OsStr::new("7200"),
                        limit.as_os_str()
                    ]
                );
                assert_eq!(fs::read_to_string(&timer)?, "61.8");
                assert_eq!(fs::read_to_string(&limit)?, "100");
                Ok(Output {
                    status: ExitStatus::from_raw(0),
                    stdout: b"{\"limit\":100,\"remaining\":61}\n".to_vec(),
                    stderr: vec![],
                })
            },
        )
        .unwrap();
        let mut expected = receipt("0-0", 100, 61);
        expected["attempt"] = json!(3);
        assert_eq!(
            fs::read_to_string(&destination).unwrap(),
            format!("{expected}\n")
        );
        let prior: Step = (100, &[50], "[100]");
        plan.check(
            Some("1-0"),
            2,
            &[prior],
            Err("invalid Omega compute charge"),
        );
        plan.check(Some("1-0"), 4, &[prior, (61, &[50], "[61]")], Ok("61\n"));
    }

    #[test]
    fn usage_requires_named_fields() {
        let plan = Plan::new(json!({"0-0":{"wave":0,"seconds":100}}));
        plan.put(
            "0-0",
            json!([
                "0-0",
                100,
                61,
                "owner/repo",
                "a".repeat(40),
                641,
                "b".repeat(64),
                2,
                2
            ]),
        );
        plan.check(
            None,
            2,
            &[(100, &[100], "[100]")],
            Err("expected a JSON object"),
        );
    }

    #[test]
    fn worker_requires_named_fields_before_allocating() {
        let plan = Plan::new(json!({
            "0-0":{"wave":0, "seconds":50, "keys":["unit"], "inputs":[]},
            "1-0":{"wave":1, "seconds":50, "keys":[], "inputs":["0-0"]}
        }));
        plan.check(Some("0-0"), 2, &[(100, &[50], "[100]")], Ok("100\n"));
        for (input, reason) in [
            (r#"{"0-0":[0,0,false,100]}"#, "expected a JSON object"),
            (
                r#"{"0-0":{"wave":0,"seconds":50},"1-0":[1,0,false,50]}"#,
                "expected a JSON object",
            ),
            (
                r#"{"0-0":{"wave":0,"seconds":50,"seconds":100}}"#,
                "duplicate field",
            ),
        ] {
            fs::write(plan.0.path().join("workers.json"), input).unwrap();
            plan.check(Some("0-0"), 2, &[], Err(reason));
        }
    }

    #[test]
    fn charge_failure_cannot_create_or_replace_a_receipt() {
        let root = tempfile::tempdir().unwrap();
        let destination = root.path().join("usage.json");
        let charge = |result: io::Result<Output>| {
            crate::charge::record_usage(
                (origin(), 2),
                "0-0",
                &root.path().join("timer"),
                &root.path().join("allocation"),
                &destination,
                |_| result,
            )
        };
        let error = charge(Err(ErrorKind::NotFound.into())).unwrap_err();
        assert_eq!(
            error.downcast_ref::<io::Error>().unwrap().kind(),
            ErrorKind::NotFound
        );
        assert!(!destination.exists());
        let original = format!("{}\n", receipt("0-0", 100, 61));
        fs::write(&destination, &original).unwrap();
        let refused = charge(Ok(Output {
            status: ExitStatus::from_raw(1 << 8),
            stdout: br#"{"limit":100,"remaining":0}"#.to_vec(),
            stderr: b"whole remaining seconds exceed the assigned range\n".to_vec(),
        }))
        .unwrap_err();
        assert_eq!(refused.to_string(), "invalid remaining Omega compute time: whole remaining seconds exceed the assigned range");
        assert_eq!(fs::read_to_string(&destination).unwrap(), original);
        for reply in [
            "[100,61]",
            r#"{"remaining":101,"limit":100}"#,
            r#"{"remaining":0,"limit":0}"#,
            r#"{"remaining":0,"limit":7201}"#,
            r#"{"remaining":5,"remaining":0,"limit":6}"#,
            r#"{"remaining":1}"#,
            r#"{"remaining":1,"limit":6}{}"#,
        ] {
            let result = charge(Ok(Output {
                status: ExitStatus::from_raw(0),
                stdout: reply.as_bytes().to_vec(),
                stderr: vec![],
            }));
            assert!(result.is_err(), "{reply}");
            assert_eq!(fs::read_to_string(&destination).unwrap(), original);
        }
    }

    #[test]
    fn replay_rejects_forged_charges_and_preserves_the_original_attempt() {
        let plan = Plan::new(json!({
            "0-0":{"wave":0,"seconds":50}, "1-0":{"wave":1,"seconds":50}
        }));
        let prior: Step = (100, &[50], "[100]");
        let next: Step = (61, &[50], "[61]");
        plan.check(Some("1-0"), 2, &[], Err("missing or unexpected"));
        for (field, value) in [
            ("remaining", json!(101)),
            ("limit", json!(101)),
            ("run", json!(87)),
            ("batch", json!("1-0")),
            ("plan_attempt", json!(1)),
            ("attempt", json!(1)),
            ("attempt", json!(3)),
            ("repository", json!("elsewhere/repo")),
            ("sha", json!("c".repeat(40))),
            ("plan", json!("c".repeat(64))),
        ] {
            let mut record = receipt("0-0", 100, 61);
            record[field] = value;
            plan.put("0-0", record);
            plan.check(
                Some("1-0"),
                2,
                &[prior],
                Err("invalid Omega compute charge for 0-0"),
            );
        }
        let mut extra = receipt("0-0", 100, 61);
        extra["extra"] = json!(true);
        plan.put("0-0", extra);
        plan.check(Some("1-0"), 2, &[prior], Err("unknown field"));
        plan.put("0-0", receipt("0-0", 100, 61));
        plan.check(Some("1-0"), 3, &[prior, next], Ok("61\n"));
        plan.put("foreign", receipt("foreign", 100, 61));
        plan.check(Some("1-0"), 3, &[], Err("missing or unexpected"));
    }

    #[test]
    fn a_failed_allocation_cannot_publish_even_a_complete_reply() {
        let plan = Plan::new(json!({
            "2-0":{"wave":2,"seconds":282}, "2-1":{"wave":2,"seconds":918}
        }));
        plan.check(
            Some("2-1"),
            2,
            &[(1200, &[282, 918], "[282,918]")],
            Ok("918\n"),
        );
        let refused = plan
            .observe(Some("2-1"), 2, &mut |_, _| {
                Ok(Output {
                    status: ExitStatus::from_raw(2 << 8),
                    stdout: b"[282,918]".to_vec(),
                    stderr: b"allocation refused".to_vec(),
                })
            })
            .unwrap_err();
        assert_eq!(
            refused.to_string(),
            "Omega compute allowance exhausted before the next wave"
        );
    }

    #[test]
    fn malformed_allocations_and_command_failures_never_publish_a_balance() {
        let plan = Plan::new(json!({
            "0-0":{"wave":0,"seconds":1},"0-1":{"wave":0,"seconds":2}
        }));
        for reply in ["[3]", "[1,1,1]", "[3,0]", "[1,1]", "[4294967295,4]"] {
            plan.check(
                Some("0-0"),
                2,
                &[(3, &[1, 2], reply)],
                Err("invalid weighted allowance response"),
            );
        }
        plan.check(
            Some("0-0"),
            2,
            &[(3, &[1, 2], "[1,2]x")],
            Err("trailing characters"),
        );
        plan.check(Some("missing"), 2, &[], Err("unknown Omega batch"));
        for kind in [
            ErrorKind::NotFound,
            ErrorKind::BrokenPipe,
            ErrorKind::TimedOut,
        ] {
            let err = plan
                .observe(Some("0-0"), 2, &mut |_, _| Err(kind.into()))
                .unwrap_err();
            assert_eq!(err.downcast_ref::<io::Error>().unwrap().kind(), kind);
        }
        for amount in [0, 7201, u32::MAX] {
            let invalid = Plan::new(json!({"0-0":{"wave":0,"seconds":amount}}));
            invalid.check(None, 2, &[], Err("invalid Omega plan compute allowance"));
        }
    }
}
