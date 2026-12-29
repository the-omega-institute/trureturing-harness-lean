#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    (r == Some(count)) <==> (success && completed && (count > 0 || !unknown)),
    (r == None::<u64>) <==> (!success || !completed || (count == 0 && unknown)),
))]
pub fn phase(success: bool, completed: bool, count: u64, unknown: bool) -> Option<u64> {
    if success && completed && (count > 0 || !unknown) {
        Some(count)
    } else {
        None
    }
}

#[cfg(not(verus_keep_ghost))]
pub use native::{quoted, record};

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::work_policy::{self, Activity, Timing};
    use num_bigint::BigUint;
    use regex::Regex;
    use serde_json::Value;
    use std::collections::{BTreeMap, HashSet};
    use std::env;
    use std::ffi::{OsStr, OsString};
    use std::fs;
    use std::io::Write;
    use std::os::unix::ffi::OsStrExt;
    use std::path::{Path, PathBuf};
    use std::sync::LazyLock;

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    static BUILT: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(r"^[^\s]+ \[[0-9]+/[0-9]+\](?: \(Optional\))? Built ([^\s:]+)").unwrap()
    });
    static COMPLETED: LazyLock<Regex> = LazyLock::new(|| {
        Regex::new(r"(?m)^Build completed successfully \([0-9]+ jobs?\)\.$").unwrap()
    });

    fn text(path: &Path) -> Result<String> {
        Ok(fs::read_to_string(path)?
            .replace("\r\n", "\n")
            .replace('\r', "\n"))
    }

    /// Match the line boundaries used by the historical Lake log and JSONL reader.
    fn lines(value: &str) -> impl Iterator<Item = &str> {
        value.split_terminator([
            '\n', '\u{000b}', '\u{000c}', '\u{001c}', '\u{001d}', '\u{001e}', '\u{0085}',
            '\u{2028}', '\u{2029}',
        ])
    }

    fn project_names(root: &Path) -> HashSet<String> {
        let mut names = HashSet::new();
        let mut dirs = vec![root.join(".lake/build")];
        while let Some(dir) = dirs.pop() {
            let Ok(entries) = fs::read_dir(&dir) else {
                continue;
            };
            for entry in entries.flatten() {
                let path = entry.path();
                if path.is_dir() {
                    if !path.is_symlink() {
                        dirs.push(path);
                    }
                    continue;
                }
                let file_name = entry.file_name();
                let Some(name) = file_name.to_str() else {
                    continue;
                };
                if let Some(stem) = name.strip_suffix(".olean") {
                    let prefix = format!("{}/", dir.display());
                    if let Some((_, module)) = prefix.split_once("/lib/lean/") {
                        names.insert(format!("{module}{stem}").replace('/', "."));
                    }
                } else if dir.ends_with("bin") && !name.contains('.') {
                    names.insert(name.to_owned());
                }
            }
        }
        names
    }

    fn phase_work(
        root: &Path,
        logs: &Path,
        phase: &str,
        names: &mut Option<HashSet<String>>,
    ) -> Result<Option<u64>> {
        let exit = logs.join(format!("{phase}.exit.log"));
        if !exit.exists() || text(&exit)?.trim() != "0" {
            return Ok(super::phase(false, false, 0, false));
        }
        let log = format!(
            "{}\n{}",
            text(&logs.join(format!("{phase}.stdout.log")))?,
            text(&logs.join(format!("{phase}.stderr.log")))?
        );
        if !COMPLETED.is_match(&log) {
            return Ok(super::phase(true, false, 0, false));
        }
        let packages: Vec<PathBuf> = fs::read_dir(root.join(".lake/packages"))
            .into_iter()
            .flatten()
            .flatten()
            .map(|e| e.path())
            .collect();
        let (mut count, mut unknown) = (0, false);
        for row in lines(&log).filter_map(|line| BUILT.captures(line)) {
            let caption = row.get(1).unwrap().as_str().rsplit('/').next().unwrap();
            let project = names
                .get_or_insert_with(|| project_names(root))
                .contains(caption);
            let dependency = !project
                && packages.iter().any(|dir| {
                    dir.join(".lake/build/lib/lean")
                        .join(caption.replace('.', "/") + ".olean")
                        .is_file()
                        || dir.join(".lake/build/bin").join(caption).is_file()
                });
            (count, unknown) = work_policy::caption(count, unknown, project, dependency)
                .ok_or("project work counter overflow")?;
        }
        Ok(super::phase(true, true, count, unknown))
    }

    fn include_activity(logs: &Path, mut report: Option<BigUint>) -> Result<Option<BigUint>> {
        let activity = text(&logs.join("native-work.jsonl"))?;
        for line in lines(&activity) {
            let row: Value = serde_json::from_str(line)?;
            let known = matches!(
                row.get("kind").and_then(Value::as_str),
                Some("extract" | "aggregate")
            );
            let count = row.get("count").and_then(Value::as_number).and_then(|n| {
                if n.as_str() == "-0" {
                    Some(BigUint::default())
                } else {
                    n.as_str().parse::<BigUint>().ok()
                }
            });
            match work_policy::activity(
                known,
                count.is_some(),
                count.as_ref().is_some_and(|n| n.bits() > 0),
            ) {
                Activity::Reject => return Err("invalid native build activity".into()),
                Activity::Unchanged => {}
                Activity::Add => {
                    let previous = report.get_or_insert_with(BigUint::default);
                    let count = count.unwrap();
                    let small = u64::try_from(&*previous)
                        .ok()
                        .zip(u64::try_from(&count).ok())
                        .and_then(|(a, b)| work_policy::add_activity(a, b));
                    if let Some(sum) = small {
                        *previous = BigUint::from(sum);
                    } else {
                        *previous += count;
                    }
                }
            }
        }
        Ok(report)
    }

    /// Python's public JSON format uses ASCII escapes, including surrogate pairs.
    pub fn quoted(value: &OsStr) -> String {
        let mut output = String::from("\"");
        for chunk in value.as_bytes().utf8_chunks() {
            let json = serde_json::to_string(chunk.valid()).expect("string is serializable");
            for ch in json[1..json.len() - 1].chars() {
                if ch.is_ascii() && ch != '\u{7f}' {
                    output.push(ch);
                } else {
                    for unit in ch.encode_utf16(&mut [0; 2]) {
                        output.push_str(&format!("\\u{unit:04x}"));
                    }
                }
            }
            // Python uses surrogateescape when decoding Unix environment and path bytes.
            for byte in chunk.invalid() {
                output.push_str(&format!("\\udc{byte:02x}"));
            }
        }
        output.push('"');
        output
    }

    // The cache command only launches the monotonic-clock producers.
    // A diagnostic failure never changes work admission or the exit code.
    fn observations(logs: &Path) -> Result<Value> {
        let mut phases = BTreeMap::<String, Timing>::new();
        let path = logs.join("native-phases.jsonl");
        if !path.is_file() {
            return Err("missing native phase activity".into());
        }
        for line in lines(&text(&path)?) {
            let row: Value = serde_json::from_str(line)?;
            let boundary = row.get("boundary").ok_or("missing boundary")?;
            let Some(start) = boundary
                .as_str()
                .and_then(|s| work_policy::boundary(s.as_bytes()))
            else {
                continue;
            };
            let name = row["phase"].as_str().ok_or("missing phase")?;
            let ms = row["monotonic_ms"].as_u64().ok_or("missing timestamp")?;
            let item = phases.entry(name.to_owned()).or_default();
            *item = work_policy::observe(*item, start, row["success"] == false, ms)
                .ok_or("phase observation overflow")?;
        }
        let mut result = serde_json::Map::new();
        for (name, item) in phases {
            let elapsed = work_policy::elapsed_ns(item.started, item.finished, item.elapsed);
            result.insert(
                name,
                serde_json::json!({
                    "elapsed_ns": elapsed, "failed": item.failed,
                    "finished": item.finished, "started": item.started
                }),
            );
        }
        Ok(Value::Object(result))
    }

    pub fn record(args: &[OsString]) -> Result<()> {
        let [root, logs, destination] = args else {
            return Err("expected ROOT LOGS DESTINATION".into());
        };
        let logs = Path::new(logs);
        match observations(logs) {
            Ok(report) => println!("LEAN_INSPECTOR_TIMING {report}"),
            Err(_) => println!("LEAN_INSPECTOR_TIMING_UNAVAILABLE"),
        }
        let root = fs::canonicalize(root)?;
        let mut names = None;
        let measured = phase_work(&root, logs, "report", &mut names)?.map(BigUint::from);
        let programs = phase_work(&root, logs, "programs", &mut names)?;
        let report = include_activity(logs, measured)?;
        let num = |n: Option<BigUint>| n.map_or_else(|| "null".to_string(), |x| x.to_string());
        let (report, programs) = (num(report), num(programs.map(BigUint::from)));
        let id = quoted(&env::var_os("GITHUB_RUN_ID").unwrap_or_default());
        let attempt = quoted(&env::var_os("GITHUB_RUN_ATTEMPT").unwrap_or_default());
        let repository = quoted(root.as_os_str());
        let destination = Path::new(destination);
        let dir = destination
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        fs::create_dir_all(dir)?;
        let mut file = tempfile::Builder::new()
            .prefix(".build-work-")
            .tempfile_in(dir)?;
        writeln!(file, "{{\"schema_version\": 1, \"run_id\": {id}, \"run_attempt\": {attempt}, \"repository\": {repository}, \"report\": {report}, \"programs\": {programs}}}")?;
        file.persist(destination)?;
        println!("LEAN_BUILD_WORK {{\"programs\": {programs}, \"report\": {report}, \"repository\": {repository}, \"run_attempt\": {attempt}, \"run_id\": {id}, \"schema_version\": 1}}");
        Ok(())
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;

        #[test]
        fn timing_accumulates_interleaved_events_and_marks_unpaired_or_negative_spans() -> Result<()>
        {
            let tmp = tempfile::tempdir()?;
            let path = tmp.path().join("native-phases.jsonl");
            assert!(observations(tmp.path()).is_err());
            fs::write(&path, "not JSON\n")?;
            assert!(observations(tmp.path()).is_err());
            fs::write(&path, concat!(
                "{\"boundary\":\"start\",\"phase\":\"inputs\",\"monotonic_ms\":2}\n",
                "{\"boundary\":\"start\",\"phase\":\"inputs\",\"monotonic_ms\":3}\n",
                "{\"boundary\":\"start\",\"phase\":\"open\",\"monotonic_ms\":0}\n",
                "{\"boundary\":\"finish\",\"phase\":\"inputs\",\"monotonic_ms\":4,\"success\":false}\n",
                "{\"boundary\":\"finish\",\"phase\":\"inputs\",\"monotonic_ms\":5}\n",
                "{\"boundary\":\"start\",\"phase\":\"clock\",\"monotonic_ms\":9}\n",
                "{\"boundary\":\"finish\",\"phase\":\"clock\",\"monotonic_ms\":8}\n",
                "{\"boundary\":\"ignored\"}\n"
            ))?;
            assert_eq!(
                observations(tmp.path())?,
                json!({
                    "inputs":{"started":2,"finished":2,"failed":1,"elapsed_ns":4000000},
                    "open":{"started":1,"finished":0,"failed":0,"elapsed_ns":null},
                    "clock":{"started":1,"finished":1,"failed":0,"elapsed_ns":null}
                })
            );
            Ok(())
        }

        #[test]
        fn missing_timing_never_hides_bad_activity_or_blocks_recovery() -> Result<()> {
            let tmp = tempfile::tempdir()?;
            let root = tmp.path();
            let dest = root.join("state/work.json");
            let work = root.join("native-work.jsonl");
            let args = [root.into(), root.into(), dest.clone().into()];
            for invalid in [
                r#"{"kind":"extract","count":true}"#,
                r#"{"kind":"aggregate","count":-1}"#,
                r#"{"kind":"extract","count":1.0}"#,
                r#"{"kind":"other","count":0}"#,
                r#"{"kind":"aggregate"}"#,
                "not JSON",
            ] {
                fs::write(&work, invalid)?;
                assert!(record(&args).is_err());
                assert!(!dest.exists());
            }
            fs::write(&work, r#"{"kind":"extract","count":0}"#)?;
            record(&args)?;
            let read = || -> Result<Value> { Ok(serde_json::from_slice(&fs::read(&dest)?)?) };
            assert_eq!(read()?["report"], Value::Null);
            fs::write(root.join("programs.exit.log"), "0\n")?;
            fs::write(
                root.join("programs.stdout.log"),
                "Build completed successfully (1 job).\n",
            )?;
            fs::write(root.join("programs.stderr.log"), "")?;
            fs::write(&work, r#"{"kind":"aggregate","count":7}"#)?;
            record(&args)?;
            let value = read()?;
            assert_eq!(value["report"], 7);
            assert_eq!(value["programs"], 0);
            assert_eq!(fs::read_dir(dest.parent().unwrap())?.count(), 1);
            Ok(())
        }
    }
}
