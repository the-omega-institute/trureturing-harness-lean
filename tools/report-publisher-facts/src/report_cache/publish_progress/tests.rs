#![cfg(not(verus_keep_ghost))]

use super::{due, native::relay, settle, Progress};
use crate::report_cache::reuse::{Names, Result};
use std::{
    fs,
    io::{self, Read},
    path::PathBuf,
    sync::{
        atomic::AtomicBool,
        mpsc::{self, Receiver},
    },
    thread,
    time::{Duration, Instant},
};

fn names(rows: &[&str]) -> Names {
    rows.iter().map(|&s| s.to_owned()).collect()
}

fn captured(
    owned: Names,
    interval: Duration,
    summary: Option<PathBuf>,
) -> Result<(Progress, Receiver<String>)> {
    let (send, receive) = mpsc::channel();
    let progress = Progress::start(2, owned, summary, interval, move |line, _| {
        send.send(line.to_owned()).map_err(io::Error::other)
    })?;
    Ok((progress, receive))
}

#[test]
fn retained_minutes_and_force_match_the_original_worker() {
    assert!(due(false, None));
    assert!(!due(false, Some(59)));
    assert!(due(false, Some(60)));
    assert!(due(false, Some(61)));
    assert!(due(true, Some(0)));
}

#[test]
fn only_owned_observations_force_output_and_the_summary_appends_the_final_line() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let path = dir.path().join("step");
    fs::write(&path, "earlier\n")?;
    let owned = names(&["C", "B", "A"]);
    let (log, lines) = captured(owned.clone(), Duration::from_secs(60), Some(path.clone()))?;
    log.assign("ready batch", &owned);
    log.activity("validate", "")?;
    log.activity("validate", "still waiting")?;
    log.observe("restored", &names(&["other"]))?;
    log.observe("restored", &names(&["A", "other"]))?;
    log.observe("restored", &names(&["A"]))?;
    log.observe("cache", &names(&["A", "B", "other"]))?;
    log.observe("cache", &names(&["B"]))?;
    log.cached(1);
    log.recover(1)?;
    log.inventory(2)?;
    log.settled(1)?;
    log.finish("incomplete wave")?;

    let output: Vec<_> = lines.into_iter().collect();
    assert_eq!(output.len(), 4);
    assert!(output[0].contains("readiness unchecked 3"));
    assert!(!output[0].contains("confirmed Actions Cache"));
    assert!(output[1].contains("confirmed Actions Cache modules 1/3"));
    assert!(output[2].contains("confirmed Actions Cache modules 2/3"));
    let last = &output[3];
    assert!(last.starts_with(concat!(
        "Early report lane 2 incomplete wave | verified published modules [#############-------] ",
        "2/3 (66.6%) | recovered 1 | ready 1 | awaiting physical report shard 0 | deferred conflicts 0 | ",
        "deferred compiler inputs 0 | confirmed Actions Cache modules 2/3 | batch ready batch ",
        "(3 reports including A, B) | stage validate ("
    )));
    assert!(last.ends_with(concat!(
        "s) | still waiting | restored module cache hits 1 | Inspector-generated ZIPs 0 | ",
        "upload-confirmed modules 2 | reused Release reports 0\n"
    )));
    assert_eq!(
        fs::read_to_string(path)?,
        format!("earlier\n### Early report lane 2\n\n```text\n{last}```\n")
    );
    Ok(())
}

#[test]
fn heartbeat_sees_uncommitted_zips_but_only_a_successful_exit_counts_them() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let modules = dir.path().join(".lake/build/lean-inspector/modules");
    fs::create_dir_all(&modules)?;
    fs::write(modules.join("D5.A.zip"), "unchanged")?;
    fs::write(modules.join("D5.B.zip"), "old")?;
    let owned = names(&["D5.A", "D5.B"]);
    let batch = names(&["D5.A", "D5.B", "Parent", "Missing"]);
    let (log, lines) = captured(owned, Duration::from_millis(10), None)?;
    let failed = log.inspection(dir.path(), &batch, 3)?;
    assert!(log.inspection(dir.path(), &batch, 3).is_err());
    fs::write(modules.join("D5.B.zip"), "incomplete")?;
    drop(failed);
    let inspector = log.inspection(dir.path(), &batch, 3)?;
    fs::write(modules.join("D5.A.zip.trace"), "new")?;
    fs::write(modules.join("D5.B.zip"), "new")?;
    fs::write(modules.join("Parent.zip"), "new")?;
    let until = Instant::now() + Duration::from_secs(5);
    loop {
        let line = lines.recv_timeout(until.saturating_duration_since(Instant::now()))?;
        if line.contains("ZIPs written in active batch 2/4 (awaiting Inspector exit)") {
            assert!(line.contains("lane 2 heartbeat"));
            assert!(line.contains("4 reports including D5.A, 3 direct inputs"));
            assert!(line.contains("Inspector-generated ZIPs 0"));
            break;
        }
    }
    inspector.complete()?;
    log.finish("complete")?;
    let last = lines.into_iter().last().expect("final progress");
    assert!(last.contains("Inspector-generated ZIPs 1"));
    assert!(!last.contains("active batch"));
    Ok(())
}

#[test]
fn invalid_counts_and_failed_summary_open_cannot_claim_success() -> Result<()> {
    assert_eq!(settle(1, usize::MAX, 0, usize::MAX), None);
    let dir = tempfile::tempdir()?;
    let (log, lines) = captured(
        Names::new(),
        Duration::from_secs(60),
        Some(dir.path().to_owned()),
    )?;
    assert!(log.recover(1).is_err());
    assert!(log.inventory(1).is_err());
    assert!(log.settled(0).is_err());
    assert!(log.inspection(dir.path(), &Names::new(), 0).is_err());
    assert!(log.observe("bad", &Names::new()).is_err());
    log.inventory(0)?;
    assert!(log.settled(1).is_err());
    assert!(log.finish("failed").is_err());
    assert_eq!(lines.recv()?, concat!(
        "Early report lane 2 failed | verified published modules [--------------------] 0/0 (0.0%) | ",
        "recovered 0 | ready 0 | awaiting physical report shard 0 | deferred conflicts 0 | deferred compiler inputs 0\n"
    ));
    Ok(())
}

#[test]
fn stopping_a_blocked_heartbeat_reaps_the_writer_without_a_reader() -> Result<()> {
    let (mut reader, writer) = io::pipe()?;
    let (started, waiting) = mpsc::channel();
    let log = Progress::start(
        3,
        Names::new(),
        None,
        Duration::from_millis(5),
        move |line, stop| {
            if !line.contains(" heartbeat ") {
                return Ok(());
            }
            started.send(()).map_err(io::Error::other)?;
            relay(&writer, &vec![b'x'; 4 * 1024 * 1024], stop, None)
        },
    )?;
    assert!(matches!(
        waiting.recv_timeout(Duration::from_millis(30)),
        Err(mpsc::RecvTimeoutError::Timeout)
    ));
    log.activity("loading", "")?;
    waiting.recv_timeout(Duration::from_secs(5))?;
    let mut one = [0];
    reader.read_exact(&mut one)?;
    let start = Instant::now();
    let failure = log.finish("failed").unwrap_err();
    assert_eq!(
        failure.downcast_ref::<io::Error>().map(io::Error::kind),
        Some(io::ErrorKind::WouldBlock)
    );
    assert!(start.elapsed() < Duration::from_secs(2));
    let mut received = Vec::new();
    reader.read_to_end(&mut received)?;
    assert!(received.iter().all(|&byte| byte == b'x'));
    Ok(())
}

#[test]
fn ordinary_output_drains_every_byte_without_changing_shared_descriptor_flags() -> Result<()> {
    use rustix::fs::fcntl_getfl;
    let (mut reader, writer) = io::pipe()?;
    let consumer = thread::spawn(move || {
        let mut received = Vec::new();
        reader.read_to_end(&mut received).map(|_| received)
    });
    let data = (0..300_000).map(|n| n as u8).collect::<Vec<_>>();
    let flags = fcntl_getfl(&writer)?;
    relay(&writer, &data, &AtomicBool::new(false), None)?;
    assert_eq!(fcntl_getfl(&writer)?, flags);
    drop(writer);
    assert_eq!(consumer.join().expect("pipe reader")?, data);
    Ok(())
}
