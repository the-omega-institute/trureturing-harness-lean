//! Select and persist the source owned by one Report workflow phase.
use crate::publication_policy::{commit_id, equal_bytes};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
enum Start {
    Select,
    Restore,
    Reject,
}

// A lost successful selection is final. A failed selection without an
// artifact can try again. Never replace a surviving selection on retry.
#[cfg_attr(verus_keep_ghost, verus_spec(step => ensures
    (step is Restore) == (count == 1 && !expired),
    (step is Select) == (count == 0 && !expired && !succeeded),
    (step is Reject) == (count > 1 || expired || (count == 0 && succeeded)),
))]
fn resume(count: usize, expired: bool, succeeded: bool) -> Start {
    if expired || count > 1 {
        Start::Reject
    } else if count == 1 {
        Start::Restore
    } else if succeeded {
        Start::Reject
    } else {
        Start::Select
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == ((requested@.len() == 0 || (backlog && requested@ == source@ && parent is None))
        && (parent is None || (parent->Some_0 > 0 && source@.len() > 0))
        && (source@.len() == 0 || (source@.len() == 40
            && forall|i: int| 0 <= i < source@.len() ==> (
                ('0' as u8) <= (#[trigger] source@[i]) <= ('9' as u8)
                || ('a' as u8) <= source@[i] <= ('f' as u8))))),
))]
fn bound(backlog: bool, requested: &[u8], source: &[u8], parent: Option<u64>) -> bool {
    (requested.is_empty() || (backlog && equal_bytes(requested, source) && parent.is_none()))
        && match parent {
            None => true,
            Some(run) => run > 0 && !source.is_empty(),
        }
        && (source.is_empty() || commit_id(source))
}

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
enum Hints {
    None,
    Published,
    Backfill,
    Live(u64),
    Cache(Option<u64>),
    Reject,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Backfill) == (requested && report && compiler),
    (result is Published) == (!requested && report),
    (result is Reject) == (requested && (!report || !compiler)),
    (result is None) == (!requested && !report),
))]
fn published(requested: bool, report: bool, compiler: bool) -> Hints {
    if requested {
        if compiler && report {
            Hints::Backfill
        } else {
            Hints::Reject
        }
    } else if report {
        Hints::Published
    } else {
        Hints::None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Live) == (live && parent is Some),
    result is Live ==> parent is Some && result == Hints::Live(parent->Some_0),
    (result is Cache) == (!live && (state@ == "missing".spec_bytes() || state@ == "staged".spec_bytes())),
    result is Cache ==> result == Hints::Cache(parent),
    (result is None) == (!live && state@ == "published".spec_bytes()),
    (result is Reject) == (if live { parent is None } else {
        state@ != "missing".spec_bytes() && state@ != "staged".spec_bytes()
            && state@ != "published".spec_bytes()
    }),
))]
fn observe(parent: Option<u64>, live: bool, state: &[u8]) -> Hints {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_strlit("missing");
        reveal_strlit("staged");
        reveal_strlit("published");
        vstd::string::is_ascii_spec_bytes("published");
        vstd::string::is_ascii_spec_bytes("missing");
        vstd::string::is_ascii_spec_bytes("staged");
        assert("published".spec_bytes().len() == 9);
        assert("missing".spec_bytes().len() == 7);
        assert("staged".spec_bytes().len() == 6);
    }
    if live {
        return match parent {
            Some(run) => Hints::Live(run),
            None => Hints::Reject,
        };
    }
    if equal_bytes(state, "missing".as_bytes()) || equal_bytes(state, "staged".as_bytes()) {
        Hints::Cache(parent)
    } else if equal_bytes(state, "published".as_bytes()) {
        Hints::None
    } else {
        Hints::Reject
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::compiler_pin::runtime::{PinResult, Reads, append, check_size, dev_tip};
    use crate::module_promotion::runtime::Scratch;
    use crate::pin_transport::runtime::Github;
    use crate::report_backlog::runtime::{backlog, published_compiler, status};
    use crate::report_parents::runtime::{current, matching};
    use serde::{Deserialize, Serialize};
    use serde_json::Value;
    use std::{
        cell::RefCell,
        env,
        ffi::OsStr,
        fs,
        io::{BufRead, BufReader, Write},
        os::unix::fs::{DirBuilderExt, OpenOptionsExt},
        path::{Path, PathBuf},
        process::{Child, ChildStdout, Command, ExitCode, Stdio},
        time::Duration,
    };

    pub(crate) trait ReportReads: Reads {
        fn repository(&self) -> &str;
        fn checks(&self, operation: &str, request: Value) -> PinResult<Value>;
        fn artifact(&self, id: u64) -> PinResult<Vec<u8>>;
        fn wait(&self);
    }

    #[derive(Default, Debug, Serialize, Deserialize, PartialEq, Eq)]
    #[serde(deny_unknown_fields)]
    pub(crate) struct Selection {
        pub source: String,
        // A recorded null means that the selection has no parent. An absent
        // key means that the saved decision is incomplete.
        #[serde(deserialize_with = "Option::<u64>::deserialize")]
        pub parent_run: Option<u64>,
    }

    #[derive(Debug)]
    pub(crate) struct Parent {
        pub run: u64,
        pub attempt: u64,
        pub status: String,
        pub conclusion: Option<String>,
        pub live: bool,
    }

    struct Reader {
        child: Child,
        out: BufReader<ChildStdout>,
    }

    impl Reader {
        fn start() -> PinResult<Self> {
            let phase = PathBuf::from(
                env::var_os("TRURETURING_REPORT_PHASE").ok_or("missing Report phase runtime")?,
            );
            let session = env::var_os("TRURETURING_REPORT_SESSION")
                .ok_or("missing Report session runtime")?;
            if !phase.is_absolute() || phase != Path::new(&session) {
                return Err("expected one installed Report phase and session runtime".into());
            }
            let mut child = Command::new(phase)
                .arg("report-archive-checks")
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()?;
            let out = BufReader::new(child.stdout.take().expect("piped report responses"));
            Ok(Self { child, out })
        }

        fn query(&mut self, op: &str, request: Value) -> PinResult<Value> {
            let input = self.child.stdin.as_mut().ok_or("closed Report reader")?;
            serde_json::to_writer(&mut *input, &(op, request))?;
            input.write_all(b"\n")?;
            input.flush()?;
            let mut line = String::new();
            self.out.read_line(&mut line)?;
            if !line.ends_with('\n') {
                return Err(format!("incomplete Report response for {op}").into());
            }
            let answer: Value = serde_json::from_str(&line)?;
            if answer.is_null() || answer.get("error").is_some() {
                return Err(format!("invalid Report decision for {op}").into());
            }
            Ok(answer)
        }

        fn finish(mut self) -> PinResult<()> {
            drop(self.child.stdin.take());
            if !self.out.fill_buf()?.is_empty() || !self.child.wait()?.success() {
                return Err("Report decision stream did not finish cleanly".into());
            }
            Ok(())
        }
    }

    impl Drop for Reader {
        fn drop(&mut self) {
            drop(self.child.stdin.take());
            if !matches!(self.child.try_wait(), Ok(Some(_))) {
                let _ = self.child.kill();
                let _ = self.child.wait();
            }
        }
    }

    pub(crate) struct Publisher {
        github: Github,
        reader: RefCell<Option<Reader>>,
    }

    impl Publisher {
        pub(crate) fn new(temp: &Path) -> PinResult<Self> {
            if !temp.is_absolute() {
                return Err("expected an absolute runner temporary directory".into());
            }
            Ok(Self {
                github: Github::new(
                    &env::var("GITHUB_REPOSITORY")?,
                    &env::var("GITHUB_SERVER_URL")?,
                    temp,
                ),
                reader: RefCell::new(None),
            })
        }

        pub(crate) fn finish(self) -> PinResult<()> {
            if let Some(reader) = self.reader.into_inner() {
                reader.finish()?;
            }
            Ok(())
        }
    }

    impl Reads for Publisher {
        fn api(&self, path: &str) -> PinResult<Value> {
            self.github.api(path)
        }
        fn optional(&self, path: &str) -> PinResult<Option<Value>> {
            self.github.optional(path)
        }
        fn pages(&self, path: &str) -> PinResult<Vec<Value>> {
            self.github.pages(path)
        }
        fn asset(&self, id: u64) -> PinResult<Vec<u8>> {
            self.github.asset(id)
        }
        fn history(&self, tip: &str, marker: Option<&str>) -> PinResult<Vec<String>> {
            self.github.history(tip, marker)
        }
        fn download(&self, run: &str, name: &str, destination: &Path) -> PinResult<()> {
            self.github.download(run, name, destination)
        }
    }

    impl ReportReads for Publisher {
        fn repository(&self) -> &str {
            self.github.repository()
        }
        fn artifact(&self, id: u64) -> PinResult<Vec<u8>> {
            self.github.artifact(id)
        }
        fn wait(&self) {
            std::thread::sleep(Duration::from_secs(20));
        }
        fn checks(&self, operation: &str, request: Value) -> PinResult<Value> {
            let mut reader = self.reader.borrow_mut();
            if reader.is_none() {
                *reader = Some(Reader::start()?);
            }
            reader.as_mut().unwrap().query(operation, request)
        }
    }

    struct Run<'a> {
        phase: &'a str,
        id: &'a str,
        attempt: u64,
        requested: &'a str,
        temp: &'a Path,
    }

    fn succeeded(reads: &impl Reads, run: &Run<'_>) -> PinResult<bool> {
        let path = format!("actions/runs/{}/jobs?filter=all&per_page=100", run.id);
        let job_name = format!("{} / pin", run.phase);
        for page in reads.pages(&path)? {
            for job in page["jobs"].as_array().ok_or("missing Report jobs")? {
                let name = job["name"].as_str().ok_or("missing job name")?;
                if name.strip_prefix("writer / ").unwrap_or(name) == job_name
                    && job.get("conclusion").ok_or("missing pin conclusion")? == "success"
                {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    fn start(reads: &impl Reads, run: &Run<'_>, name: &str) -> PinResult<Start> {
        if run.attempt == 1 {
            return Ok(Start::Select);
        }
        let mut count = 0;
        let mut expired = false;
        for page in reads.pages(&format!("actions/runs/{}/artifacts?per_page=100", run.id))? {
            for row in page["artifacts"]
                .as_array()
                .ok_or("missing Report artifacts")?
            {
                if row["name"].as_str().ok_or("missing artifact name")? == name {
                    count += 1;
                    expired |= row["expired"].as_bool().ok_or("missing pin expiry")?;
                }
            }
        }
        Ok(resume(count, expired, count == 0 && succeeded(reads, run)?))
    }

    fn restore(reads: &impl Reads, run: &Run<'_>, name: &str) -> PinResult<Selection> {
        let dir = Scratch::named(run.temp, "report-pin-restore")?;
        reads.download(run.id, name, &dir.0)?;
        let file = dir.0.join("selection.json");
        if !file.symlink_metadata()?.is_file() {
            return Err("expected a regular Report selection".into());
        }
        decode_selection(&fs::read(file)?)
    }

    fn decode_selection(raw: &[u8]) -> PinResult<Selection> {
        // Serde also accepts a struct as a positional array. A saved pin
        // requires named fields. Decode directly to retain duplicate checks.
        if !raw.trim_ascii_start().starts_with(b"{") {
            return Err("Report selection must be a JSON object".into());
        }
        Ok(serde_json::from_slice(raw)?)
    }

    fn select(reads: &impl ReportReads, run: &Run<'_>) -> PinResult<(Selection, bool)> {
        let name = format!("report-pin-{}-{}", run.phase, run.id);
        let requested = !run.requested.is_empty();
        let is_backlog = run.phase == "backlog";
        if !is_backlog && (run.phase != "current" || requested) {
            return Err("invalid Report phase or backfill request".into());
        }
        let step = start(reads, run, &name)?;
        let selection = match step {
            Start::Reject => return Err("lost, expired or duplicate Report pin".into()),
            Start::Restore => restore(reads, run, &name)?,
            Start::Select if requested => Selection {
                source: run.requested.to_owned(),
                parent_run: None,
            },
            Start::Select if is_backlog => backlog(reads)?,
            Start::Select => match current(reads)? {
                Some(selected) => selected,
                None => Selection {
                    source: published_compiler(reads)?.unwrap_or_default(),
                    parent_run: None,
                },
            },
        };
        if !bound(
            is_backlog,
            run.requested.as_bytes(),
            selection.source.as_bytes(),
            selection.parent_run,
        ) {
            return Err("invalid Report pin or mismatched backfill".into());
        }
        Ok((selection, matches!(step, Start::Select)))
    }

    fn hints(reads: &impl ReportReads, selection: &Selection, explicit: bool) -> PinResult<Hints> {
        let source = &selection.source;
        if source.is_empty() {
            return Ok(Hints::None);
        }
        reads.history(&dev_tip(reads)?, Some(source))?;
        let compiler = explicit && status(reads, source, false)? == "published";
        let report = (!explicit || compiler) && status(reads, source, true)? == "published";
        let result = published(explicit, report, compiler);
        if !matches!(result, Hints::None) {
            return Ok(result);
        }
        let parent = match selection.parent_run {
            None => None,
            saved => matching(reads, source, saved)?,
        };
        let live = parent.as_ref().is_some_and(|p| p.live);
        let state = if live {
            ""
        } else {
            status(reads, source, false)?
        };
        Ok(observe(parent.map(|p| p.run), live, state.as_bytes()))
    }

    fn publish(
        temp: &Path,
        output: &Path,
        selection: &Selection,
        fresh: bool,
        hints: Hints,
    ) -> PinResult<()> {
        let source = &selection.source;
        let mut fields = format!("source={source}\nupload={fresh}\n");
        match hints {
            Hints::Reject => return Err("required split publication is unavailable".into()),
            Hints::None => (),
            Hints::Published => fields.push_str("already_published=true\n"),
            Hints::Backfill => {
                fields.push_str(&format!("already_published=true\ncache_source={source}\n"))
            }
            Hints::Live(id) => fields.push_str(&format!("parent_run={id}\n")),
            Hints::Cache(parent) => {
                fields.push_str(&format!("cache_source={source}\n"));
                if let Some(run) = parent {
                    fields.push_str(&format!("parent_run={run}\n"));
                }
            }
        }
        let mut output = fs::OpenOptions::new().append(true).open(output)?;
        if !fresh {
            append(&mut output, &fields)?;
            return Ok(());
        }
        let line = serde_json::to_string(selection)? + "\n";
        check_size(0, &line)?;
        let dir = temp.join("pin");
        match fs::DirBuilder::new().mode(0o700).create(&dir) {
            Ok(()) => (),
            Err(e)
                if e.kind() == std::io::ErrorKind::AlreadyExists
                    && dir.symlink_metadata()?.is_dir()
                    && fs::read_dir(&dir)?.next().is_none() =>
            {
                ()
            }
            Err(e) => return Err(e.into()),
        }
        let path = dir.join("selection.json");
        let mut file = fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(&path)?;
        if let Err(e) = file
            .write_all(line.as_bytes())
            .and_then(|()| append(&mut output, &fields))
        {
            fs::remove_file(path)?;
            return Err(e.into());
        }
        Ok(())
    }

    fn execute(phase: &OsStr) -> PinResult<()> {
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
            return Err("invalid Report workflow environment".into());
        }
        let requested = env::var_os("REPORT_BACKFILL_SOURCE").unwrap_or_default();
        let run = Run {
            phase: phase.to_str().ok_or("invalid Report phase")?,
            id: &id,
            attempt,
            requested: requested.to_str().ok_or("invalid backfill commit")?,
            temp: &temp,
        };
        let reads = Publisher::new(&temp)?;
        let result = select(&reads, &run).and_then(|(selection, fresh)| {
            let fields = hints(&reads, &selection, !run.requested.is_empty())?;
            Ok((selection, fresh, fields))
        });
        reads.finish()?;
        let (selection, fresh, fields) = result?;
        publish(&temp, &output, &selection, fresh, fields)
    }

    pub(crate) fn run(phase: &OsStr) -> ExitCode {
        match execute(phase) {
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

        #[test]
        fn saved_selection_requires_both_fields() {
            for raw in [
                r#"["",null]"#,
                r#"{}"#,
                r#"{"source":""}"#,
                r#"{"source":"","parent_run":false}"#,
                r#"{"source":"","source":"","parent_run":null}"#,
                r#"{"source":"","parent_run":-1}"#,
            ] {
                assert!(decode_selection(raw.as_bytes()).is_err());
            }
            assert_eq!(
                decode_selection(br#" {"source":"","parent_run":null}"#).unwrap(),
                Selection::default()
            );
        }

        #[test]
        fn owner_is_never_inferred_from_an_empty_or_mismatched_pin() {
            let sha = "c".repeat(40);
            let other = "a".repeat(40);
            assert!(!bound(true, other.as_bytes(), sha.as_bytes(), None));
            assert!(!bound(true, sha.as_bytes(), sha.as_bytes(), Some(1)));
            assert!(!bound(false, b"", b"", Some(2)));
            assert!(!bound(false, b"", sha.as_bytes(), Some(0)));
            assert!(bound(true, sha.as_bytes(), sha.as_bytes(), None));
            assert!(bound(false, b"", sha.as_bytes(), Some(1)));
        }

        #[test]
        fn compiler_hints_require_live_ownership_or_an_unfinished_index() {
            assert_eq!(observe(Some(2), true, b""), Hints::Live(2));
            assert_eq!(observe(None, true, b""), Hints::Reject);
            assert_eq!(observe(Some(2), false, b"published"), Hints::None);
            assert_eq!(observe(Some(2), false, b"staged"), Hints::Cache(Some(2)));
            assert_eq!(observe(None, false, b"missing"), Hints::Cache(None));
            assert_eq!(observe(Some(2), false, b"legacy"), Hints::Reject);
        }
    }
}
