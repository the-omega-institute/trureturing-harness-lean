//! Compiler checkpoints for the protected Report coordinator, worker and backfill.
//! The coordinator keeps its page cursor. A child receives only the assignment snapshot.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(scan => ensures
    scan == (!started || (interrupted && due)),
))]
fn scan_needed(started: bool, interrupted: bool, due: bool) -> bool {
    !started || (interrupted && due)
}

#[cfg_attr(verus_keep_ghost, verus_spec(stop => ensures
    stop <==> page == 1 || gaps >= 2,
))]
fn pause_scan(page: u64, gaps: usize) -> bool {
    page == 1 || gaps >= 2
}

#[cfg_attr(verus_keep_ghost, verus_spec(delay => ensures
    delay.is_some() <==> initial && attempt < 3,
    delay.is_some() ==> delay.unwrap() == (if attempt == 0 { 1int }
        else if attempt == 1 { 2int } else { 4int }),
))]
fn page_retry(initial: bool, attempt: u8) -> Option<u64> {
    match (initial, attempt) {
        (true, 0) => Some(1),
        (true, 1) => Some(2),
        (true, 2) => Some(4),
        _ => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(advance => ensures
    advance <==> rows < 100 || !all_current,
))]
fn advance_watermark(rows: usize, all_current: bool) -> bool {
    rows < 100 || !all_current
}

// The initial page has an outer retry schedule. The Release budget applies
// independently to each request and to any wait directed by GitHub.
#[cfg_attr(verus_keep_ghost, verus_spec(retry => ensures
    retry <==> attempt < 7 && wait_ns < remaining_ns,
))]
pub(super) fn retry_quota(attempt: u8, wait_ns: u128, remaining_ns: u128) -> bool {
    attempt < 7 && wait_ns < remaining_ns
}

enum Refresh {
    Idle,
    Repair,
    Update,
}

#[cfg_attr(verus_keep_ghost, verus_spec(step => ensures
    (step is Repair) <==> !interrupted && due && gaps,
    (step is Update) <==> !interrupted && due && !gaps && watermark,
    (step is Idle) <==> interrupted || !due || (!gaps && !watermark),
))]
fn refresh(interrupted: bool, due: bool, gaps: bool, watermark: bool) -> Refresh {
    if interrupted || !due {
        Refresh::Idle
    } else if gaps {
        Refresh::Repair
    } else if watermark {
        Refresh::Update
    } else {
        Refresh::Idle
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use reader::run;

#[cfg(not(verus_keep_ghost))]
mod reader {
    use super::super::{
        addresses::{merge, Address},
        request::publisher,
        transport::{Failure, Http, Result},
    };
    use super::{advance_watermark, page_retry, pause_scan, refresh, scan_needed, Refresh};
    use serde::{Deserialize, Serialize};
    use serde_json::Value;
    use std::{
        collections::BTreeMap,
        env,
        io::{self, BufRead, Write},
        time::{Duration, Instant},
    };

    const INTERVAL: Duration = Duration::from_secs(180);
    type Entries = BTreeMap<String, Address>;

    #[derive(Default, Serialize, Deserialize)]
    struct Snapshot {
        entries: Entries,
        after: Option<String>,
        #[serde(default)]
        gaps: Vec<u64>,
        head: Option<String>,
    }

    struct Reader {
        data: Snapshot,
        started: bool,
        resume: Option<u64>,
        next_poll: Instant,
        page: u64,
        newest: Option<String>,
    }

    trait Pages {
        fn now(&self) -> Instant;
        fn timestamp(&self) -> String;
        fn page(&self, page: u64) -> Result<Vec<Value>>;
        fn wait(&self, seconds: u64);
    }

    struct Github {
        http: Http,
        deadline: Instant,
    }

    impl Pages for Github {
        fn now(&self) -> Instant {
            Instant::now()
        }
        fn timestamp(&self) -> String {
            let now = time::OffsetDateTime::now_utc();
            format!(
                "{:04}-{:02}-{:02}T{:02}:{:02}:{:02}.000000Z",
                now.year(),
                u8::from(now.month()),
                now.day(),
                now.hour(),
                now.minute(),
                now.second()
            )
        }
        fn page(&self, page: u64) -> Result<Vec<Value>> {
            self.http.compiler_page(page, self.deadline)
        }
        fn wait(&self, seconds: u64) {
            std::thread::sleep(Duration::from_secs(seconds));
        }
    }

    fn fetch(source: &impl Pages, page: u64, initial: bool) -> Result<Vec<Value>> {
        let mut attempt = 0;
        loop {
            match source.page(page) {
                Ok(rows) => return Ok(rows),
                Err(error) => {
                    let Some(seconds) = page_retry(initial, attempt) else {
                        eprintln!("Compiler unit inventory page {page} unavailable after {} attempt(s) ({error})",attempt+1);
                        return Err(error);
                    };
                    source.wait(seconds);
                    attempt += 1;
                }
            }
        }
    }

    fn created(row: &Value) -> Result<String> {
        row["created_at"]
            .as_str()
            .map(str::to_owned)
            .ok_or_else(|| Failure::invalid("missing compiler checkpoint timestamp"))
    }

    impl Reader {
        fn new(snapshot: Option<Snapshot>, now: Instant) -> Self {
            Self {
                started: snapshot.is_some(),
                data: snapshot.unwrap_or_default(),
                resume: None,
                next_poll: now + INTERVAL,
                page: 1,
                newest: None,
            }
        }

        fn snapshot(&mut self, source: &impl Pages, writer: &mut impl Write) -> Result<()> {
            if !scan_needed(
                self.started,
                self.resume.is_some(),
                source.now() >= self.next_poll,
            ) {
                self.poll(source);
                return emit(writer, &self.data);
            }
            self.started = true;
            let started = source.timestamp();
            let mut page = self.resume.take().unwrap_or(1);
            loop {
                match fetch(source, page, true) {
                    Err(_) if pause_scan(page, self.data.gaps.len()) => {
                        self.resume = Some(page);
                        self.next_poll = source.now() + INTERVAL;
                        // Only this assignment inherits the interrupted page as a gap.
                        // The parent retries it as a continuation of its scan.
                        let mut gaps = self.data.gaps.clone();
                        gaps.push(page);
                        return emit(
                            writer,
                            &SnapshotView {
                                entries: &self.data.entries,
                                after: None,
                                gaps,
                                head: None,
                            },
                        );
                    }
                    Err(_) => self.data.gaps.push(page),
                    Ok(rows) => {
                        if page == 1 {
                            self.data.head = Some(match rows.first() {
                                Some(row) => created(row)?,
                                None => started.clone(),
                            });
                        }
                        merge(&mut self.data.entries, &rows, None)?;
                        if rows.len() < 100 {
                            self.data.after = if self.data.gaps.is_empty() {
                                self.data.head.clone()
                            } else {
                                None
                            };
                            return emit(writer, &self.data);
                        }
                    }
                }
                page = page
                    .checked_add(1)
                    .ok_or_else(|| Failure::invalid("inventory page overflow"))?;
            }
        }

        fn poll(&mut self, source: &impl Pages) {
            if let Err(error) = self.update(source) {
                eprintln!("Compiler unit update unavailable ({error})");
            }
        }

        fn update(&mut self, source: &impl Pages) -> Result<()> {
            let now = source.now();
            let interrupted = self.resume.is_some();
            let due = now >= self.next_poll;
            if !interrupted && due {
                self.next_poll = now + INTERVAL;
            }
            match refresh(
                interrupted,
                due,
                !self.data.gaps.is_empty(),
                self.data.after.is_some(),
            ) {
                Refresh::Idle => Ok(()),
                Refresh::Repair => {
                    let Ok(rows) = fetch(source, self.data.gaps[0], false) else {
                        return Ok(());
                    };
                    merge(&mut self.data.entries, &rows, None)?;
                    self.data.gaps.remove(0);
                    if self.data.gaps.is_empty() {
                        self.data.after = self.data.head.clone();
                    }
                    Ok(())
                }
                Refresh::Update => {
                    // Keep an unfinished scan across polls and only advance the watermark
                    // once every row at the previous timestamp has been observed.
                    for _ in 0..3 {
                        let Ok(rows) = fetch(source, self.page, false) else {
                            return Ok(());
                        };
                        if self.page == 1 {
                            self.newest = match rows.first() {
                                Some(row) => Some(created(row)?),
                                None => self.data.after.clone(),
                            };
                        }
                        let all_current =
                            merge(&mut self.data.entries, &rows, self.data.after.as_deref())?;
                        if advance_watermark(rows.len(), all_current) {
                            self.page = 1;
                            self.data.after = self.newest.clone();
                            break;
                        }
                        self.page = self
                            .page
                            .checked_add(1)
                            .ok_or_else(|| Failure::invalid("inventory page overflow"))?;
                    }
                    Ok(())
                }
            }
        }
    }

    #[derive(Serialize)]
    struct SnapshotView<'a> {
        entries: &'a Entries,
        after: Option<&'a str>,
        gaps: Vec<u64>,
        head: Option<&'a str>,
    }

    fn emit(out: &mut impl Write, value: &impl Serialize) -> Result<()> {
        serde_json::to_writer(&mut *out, value)
            .map_err(|_| Failure::invalid("compiler inventory output failed"))?;
        out.write_all(b"\n")?;
        out.flush()?;
        Ok(())
    }

    #[derive(Deserialize)]
    #[serde(rename_all = "lowercase")]
    enum Request {
        Snapshot,
        Poll,
    }

    fn serve(service: &impl Pages, input: impl BufRead, mut out: impl Write) -> Result<()> {
        let mut lines = input.lines();
        let first = lines
            .next()
            .ok_or_else(|| Failure::invalid("missing compiler inventory"))??;
        let inherited: Option<Snapshot> = serde_json::from_str(&first)
            .map_err(|_| Failure::invalid("invalid compiler inventory"))?;
        if let Some(data) = &inherited {
            if data.gaps.contains(&0) {
                return Err(Failure::invalid("invalid compiler inventory gap"));
            }
        }
        let mut reader = Reader::new(inherited, service.now());
        emit(&mut out, &true)?;
        for line in lines {
            match serde_json::from_str(&line?)
                .map_err(|_| Failure::invalid("unknown compiler inventory operation"))?
            {
                Request::Snapshot => reader.snapshot(service, &mut out)?,
                Request::Poll => {
                    reader.poll(service);
                    emit(&mut out, &reader.data.entries)?;
                }
            }
        }
        Ok(())
    }

    pub(crate) fn run() -> std::result::Result<(), Box<dyn std::error::Error>> {
        let get = |name: &str| env::var(name).unwrap_or_default();
        if !publisher(&get, &get("GITHUB_EVENT_NAME")) {
            return Err("Compiler unit inventory requires the protected report publisher".into());
        }
        let timeout = env::var_os("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS");
        let seconds = crate::operation_budget::operation_timeout(
            timeout.as_ref().map(|s| s.as_encoded_bytes()),
        )
        .ok_or("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS must be 1..21600")?;
        let service = Github {
            http: Http::new(),
            deadline: Instant::now() + Duration::from_secs(seconds.into()),
        };
        serve(&service, io::stdin().lock(), io::stdout().lock())?;
        Ok(())
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::report_cache::sdk;
        use serde_json::json;
        use std::cell::{Cell, RefCell};
        use std::collections::VecDeque;

        #[derive(Default)]
        struct Source {
            epoch: std::cell::OnceCell<Instant>,
            seconds: Cell<u64>,
            pages: RefCell<VecDeque<Option<Vec<Value>>>>,
            requested: RefCell<Vec<u64>>,
            waits: RefCell<Vec<u64>>,
        }
        impl Source {
            fn feed(&self, values: impl IntoIterator<Item = Option<Vec<Value>>>) {
                self.pages.borrow_mut().extend(values);
            }
            fn at(&self, t: u64) {
                self.seconds.set(t);
            }
            fn reader(&self) -> Reader {
                Reader::new(None, self.now())
            }
        }
        impl Pages for Source {
            fn now(&self) -> Instant {
                *self.epoch.get_or_init(Instant::now) + Duration::from_secs(self.seconds.get())
            }
            fn timestamp(&self) -> String {
                "2026-01-05T00:00:00.000000Z".to_owned()
            }
            fn page(&self, page: u64) -> Result<Vec<Value>> {
                self.requested.borrow_mut().push(page);
                self.pages
                    .borrow_mut()
                    .pop_front()
                    .expect("unexpected page")
                    .ok_or_else(|| Failure::http(503))
            }
            fn wait(&self, seconds: u64) {
                self.waits.borrow_mut().push(seconds);
                self.at(self.seconds.get() + seconds);
            }
        }
        fn row(id: &str, sha: &str, date: &str) -> Value {
            json!({"key":format!("lean-compiler-unit-v1-{}-{}-17",id.repeat(64),sha.repeat(64)),
                "ref":"refs/heads/dev","version":sdk::version(),"created_at":date})
        }
        fn snapshot(r: &mut Reader, s: &Source) -> Value {
            let mut bytes = vec![];
            r.snapshot(s, &mut bytes).unwrap();
            serde_json::from_slice(&bytes).unwrap()
        }

        #[test]
        fn retries_the_same_page_and_resumes_only_in_the_coordinator() {
            let s = Source::default();
            let mut reader = s.reader();
            s.feed([Some(vec![row("a", "1", "b"); 100])]);
            s.feed(vec![None; 12]);
            let child = snapshot(&mut reader, &s);
            assert_eq!(child["gaps"], json!([2, 3, 4]));
            assert!(child["head"].is_null() && child["after"].is_null());
            assert_eq!(reader.resume, Some(4));
            assert_eq!(reader.data.gaps, vec![2, 3]);
            assert_eq!(*s.waits.borrow(), [1, 2, 4].repeat(3));
            assert_eq!(
                *s.requested.borrow(),
                [1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4]
            );
            s.at(200);
            snapshot(&mut reader, &s);
            s.at(201);
            s.feed([Some(vec![row("b", "2", "a")])]);
            let resumed = snapshot(&mut reader, &s);
            assert_eq!(resumed["head"], "b");
            assert_eq!(resumed["gaps"], json!([2, 3]));
            assert_eq!(resumed["entries"].as_object().unwrap().len(), 2);
            assert_eq!(s.requested.borrow().last(), Some(&4));

            let mut lane = Reader::new(Some(serde_json::from_value(child).unwrap()), s.now());
            assert_eq!(lane.resume, None);
            s.at(380);
            lane.poll(&s);
            s.feed([None, Some(vec![]), Some(vec![])]);
            for t in [381, 561, 741] {
                s.at(t);
                lane.poll(&s);
            }
            assert!(s.requested.borrow().ends_with(&[2, 2, 3]));
            assert_eq!(lane.data.gaps, [4]);
        }

        #[test]
        fn interrupted_first_page_uses_its_own_resume_deadline() {
            let s = Source::default();
            s.feed([None, None, None, None, Some(vec![])]);
            let mut reader = s.reader();
            let stopped = snapshot(&mut reader, &s);
            assert_eq!(
                stopped,
                json!({"entries":{},"head":null,"after":null,"gaps":[1]})
            );
            assert_eq!(reader.resume, Some(1));
            s.at(186);
            reader.poll(&s);
            s.at(187);
            let ready = snapshot(&mut reader, &s);
            assert_eq!(ready["head"], s.timestamp());
            assert_eq!(ready["after"], s.timestamp());
            assert_eq!(*s.requested.borrow(), [1; 5]);
        }

        #[test]
        fn same_second_observations_and_a_failed_continuation_keep_the_original_selection() {
            let s = Source::default();
            let mut reader = s.reader();
            // Long preparation does not reset the reader's first poll deadline.
            s.at(190);
            s.feed([
                Some(vec![row("a", "1", "a")]),
                Some(vec![row("b", "2", "h"); 100]),
                Some(vec![row("b", "3", "g"); 100]),
                Some(vec![row("c", "4", "e"); 100]),
                None,
                Some(vec![
                    row("a", "5", "a"),
                    row("d", "6", "a"),
                    row("e", "7", "0"),
                ]),
            ]);
            let initial = snapshot(&mut reader, &s);
            assert_eq!(initial["after"], "a");
            reader.poll(&s);
            assert_eq!(reader.page, 4);
            assert_eq!(reader.data.after.as_deref(), Some("a"));
            s.at(370);
            reader.poll(&s);
            assert_eq!(reader.page, 4);
            s.at(550);
            reader.poll(&s);
            assert_eq!(*s.requested.borrow(), [1, 1, 2, 3, 4, 4]);
            assert_eq!(reader.data.after.as_deref(), Some("h"));
            assert_eq!(reader.page, 1);
            assert_eq!(reader.data.entries.len(), 4);
            for (id, sha) in [("a", "1"), ("b", "2"), ("c", "4"), ("d", "6")] {
                assert_eq!(reader.data.entries[&id.repeat(64)].sha256, sha.repeat(64));
            }
        }

        #[test]
        fn a_malformed_update_keeps_the_cursor_for_the_next_observation() {
            let s = Source::default();
            let mut r = s.reader();
            s.feed([
                Some(vec![row("a", "1", "a")]),
                Some(vec![row("b", "2", "b"), json!({})]),
                Some(vec![row("c", "3", "c")]),
            ]);
            snapshot(&mut r, &s);
            s.at(180);
            r.poll(&s);
            assert_eq!(r.data.entries.len(), 1);
            assert_eq!(r.data.after.as_deref(), Some("a"));
            s.at(360);
            r.poll(&s);
            assert_eq!(r.data.entries.len(), 2);
            assert_eq!(r.data.after.as_deref(), Some("c"));
        }

        #[test]
        fn preparing_a_backfill_does_not_list_the_inventory_until_needed() {
            let s = Source::default();
            s.feed([Some(vec![])]);
            let mut out = Vec::new();
            serve(
                &s,
                &b"null\n\"poll\"\n\"snapshot\"\n\"snapshot\"\n"[..],
                &mut out,
            )
            .unwrap();
            let answers: Vec<Value> = serde_json::Deserializer::from_slice(&out)
                .into_iter()
                .map(|r| r.unwrap())
                .collect();
            assert_eq!(
                answers,
                vec![
                    json!(true),
                    json!({}),
                    json!({"entries":{},"gaps":[],"head":s.timestamp(),"after":s.timestamp()}),
                    answers[2].clone()
                ]
            );
            assert_eq!(*s.requested.borrow(), [1]);
            assert!(serve(&s, &b"{}\n"[..], &mut out).is_err());
        }
    }
}
