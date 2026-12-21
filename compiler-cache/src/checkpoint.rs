//! Protected cold-release checkpoint admission and orchestration.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures allowed == (
    protected && integration && scenario && writes && (push || dispatch)
)))]
pub fn authorize(
    protected: bool,
    integration: bool,
    scenario: bool,
    writes: bool,
    push: bool,
    dispatch: bool,
) -> bool {
    protected && integration && scenario && writes && (push || dispatch)
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn significant(s: Seq<u8>, start: int) -> bool {
        &&& 0 <= start <= s.len()
        &&& forall|j: int| 0 <= j < start ==> (#[trigger] s[j]) == ('0' as u8)
        &&& start == s.len() || s[start] != ('0' as u8)
    }

    spec fn first_less(p: Seq<u8>, c: Seq<u8>, start: int, i: int) -> bool {
        &&& 0 <= i < p.len()
        &&& p[i] < c[start + i]
        &&& forall|k: int| 0 <= k < i ==> (#[trigger] p[k]) == c[start + k]
    }
}

// Trim the current attempt only. Both attempts can exceed machine integers.
#[cfg_attr(verus_keep_ghost, verus_spec(less => ensures
    exists|start: int| #[trigger] significant(current@, start)
        && (less == (previous.len() < current.len() - start
            || (previous.len() == current.len() - start
                && exists|i: int| #[trigger] first_less(previous@, current@, start, i))))
))]
fn earlier(previous: &[u8], current: &[u8]) -> bool {
    let mut start = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant start <= current.len(),
            forall|j: int| 0 <= j < start ==> (#[trigger] current@[j]) == ('0' as u8),
        decreases current.len() - start,
    ))]
    while start < current.len() && current[start] == ('0' as u8) {
        start += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(significant(current@, start as int)); }
    let len = current.len() - start;
    if previous.len() != len {
        return previous.len() < len;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= previous.len(), previous.len() + start == current.len(),
            significant(current@, start as int),
            forall|k: int| 0 <= k < i ==> (#[trigger] previous@[k]) == current@[start + k],
        decreases previous.len() - i,
    ))]
    while i < previous.len() {
        if previous[i] != current[start + i] {
            #[cfg(verus_keep_ghost)]
            proof! {
                if previous@[i as int] < current@[start + i] {
                    assert(first_less(previous@, current@, start as int, i as int));
                    assert(exists|j: int| #[trigger] first_less(previous@, current@, start as int, j));
                } else {
                    assert forall|j: int| !(#[trigger] first_less(previous@, current@, start as int, j)) by {
                        if j > i {
                            assert(previous@[i as int] != current@[start + i]);
                        }
                    }
                }
            }
            return previous[i] < current[start + i];
        }
        i += 1;
    }
    false
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures allowed == (
    positive && owner && binding && nonempty && ((same_run && earlier) || (!same_run && dispatch))
)))]
pub fn predecessor(
    positive: bool,
    owner: bool,
    binding: bool,
    nonempty: bool,
    same_run: bool,
    earlier: bool,
    dispatch: bool,
) -> bool {
    positive && owner && binding && nonempty && ((same_run && earlier) || (!same_run && dispatch))
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures allowed == (
    authorized && index_matches && requested == verified && (restoring || requested > 0)
)))]
pub fn commit(
    authorized: bool,
    index_matches: bool,
    requested: usize,
    verified: usize,
    restoring: bool,
) -> bool {
    authorized && index_matches && requested == verified && (restoring || requested > 0)
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::{authorize, earlier, predecessor};
    use crate::{
        checkpoint_archive::runtime::restore, checkpoint_binding::runtime::binding,
        checkpoint_index::runtime::read, checkpoint_pack::runtime::pack, progress::runtime::guard,
    };
    use serde_json::{Value, json};
    use std::collections::{BTreeMap, BTreeSet};
    use std::ffi::OsString;
    use std::io::Write;
    use std::{env, fs::OpenOptions};
    use std::{
        fs::{self, File},
        os::unix::fs::OpenOptionsExt,
        path::{Path, PathBuf},
        process::ExitCode,
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    fn env(name: &str) -> String {
        env::var(name).unwrap_or_default()
    }

    fn branch_suffix(value: &str, prefix: &str) -> bool {
        value.strip_prefix(prefix).is_some_and(|suffix| {
            !suffix.is_empty()
                && suffix
                    .bytes()
                    .all(|c| c.is_ascii_alphanumeric() || b"._/-".contains(&c))
        })
    }

    fn hex(value: &str, len: usize) -> bool {
        value.len() == len
            && value
                .bytes()
                .all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))
    }

    fn decimal(value: &str) -> bool {
        !value.starts_with('0') && !value.is_empty() && value.bytes().all(|c| c.is_ascii_digit())
    }

    fn manual() -> bool {
        let reference = env("STRATALINT_CACHE_SOURCE_REF");
        let source = env("STRATALINT_CACHE_SOURCE_COMMIT");
        env("GITHUB_EVENT_NAME") == "workflow_dispatch"
            && env("STRATALINT_CACHE_SOURCE_VALIDATED") == "true"
            && (reference == "refs/heads/dev"
                || branch_suffix(&reference, "refs/heads/integration-"))
            && reference == env("GITHUB_REF")
            && hex(&source, 40)
            && source != "0".repeat(40)
            && source == env("STRATALINT_CACHE_CHECKED_OUT_SHA")
    }

    fn entries(record: &Value, restoring: bool) -> Result<BTreeMap<String, String>> {
        let mut selected: BTreeMap<String, String> =
            serde_json::from_value(record["entries"].clone())?;
        if selected.values().any(|value| !hex(value, 64)) {
            return Err("invalid checkpoint digest".into());
        }
        if restoring {
            selected.remove("report");
        }
        Ok(selected)
    }

    fn installation_guard(root: &Path) -> Result<Option<File>> {
        let config = env::var_os("TRURETURING_REG_CONFIG_DIR")
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
            .unwrap_or_else(|| root.join(".config/mise/conf.d"));
        if !root.join("Meta/tools-release.json").is_file()
            && !config.join("reg-workspace.toml").is_file()
        {
            return Ok(None);
        }
        let cache = root.join("build/tools-releases");
        for dir in [root.join("build"), cache.clone()] {
            if !dir.try_exists()? {
                fs::create_dir(&dir)?;
            }
            if !dir.symlink_metadata()?.is_dir() {
                return Err("invalid installation lock directory".into());
            }
        }
        let flags = rustix::fs::OFlags::NOFOLLOW | rustix::fs::OFlags::NONBLOCK;
        let lock = OpenOptions::new()
            .create(true)
            .append(true)
            .custom_flags(flags.bits() as i32)
            .open(cache.join("install.lock"))?;
        if !lock.metadata()?.is_file() {
            return Err("invalid installation lock".into());
        }
        lock.try_lock_shared()?;
        Ok(Some(lock))
    }

    fn cache_guard(root: &Path, shared: bool) -> Result<File> {
        let lake = root.join(".lake");
        if lake.is_symlink() {
            return Err("Actions shards require a private build".into());
        }
        guard(&lake, shared)
    }

    fn restore_checkpoint(root: &Path, artifact: &Path, prior: &Value) -> Result<usize> {
        let selected = entries(prior, true)?;
        if selected.is_empty() {
            return Ok(0);
        }
        let _cache = cache_guard(root, false)?;
        restore(root, artifact, &selected)?;
        Ok(selected.values().collect::<BTreeSet<_>>().len())
    }

    fn with_output(path: Option<&Path>, operation: impl FnOnce() -> Result<usize>) -> Result<()> {
        // Keep the opened handle across the filesystem changes made by pack or restore.
        let mut file = path
            .map(|path| OpenOptions::new().create(true).append(true).open(path))
            .transpose()?;
        let count = operation()?;
        let output = format!("available={count}\n");
        if let Some(file) = file.as_mut() {
            file.write_all(output.as_bytes())?;
        }
        print!("{output}");
        Ok(())
    }

    fn run_checkpoint(args: &[OsString]) -> Result<()> {
        let (op, values) = args.split_first().ok_or("missing checkpoint operation")?;
        let restoring = op == "checkpoint-restore";
        if !restoring && op != "checkpoint-pack" {
            return Err("invalid checkpoint operation".into());
        }
        let mut flags = BTreeMap::new();
        for pair in values.chunks(2) {
            let [key, value] = pair else {
                return Err("checkpoint flag requires a value".into());
            };
            let key = key.to_str().ok_or("invalid checkpoint flag")?;
            if !matches!(
                key,
                "--repository"
                    | "--state"
                    | "--artifact-directory"
                    | "--index"
                    | "--anchor"
                    | "--previous-run"
                    | "--previous-attempt"
            ) || flags.insert(key, value).is_some()
            {
                return Err(format!("unexpected checkpoint flag {key}").into());
            }
        }
        let value = |key: &str| flags.get(key).and_then(|v| v.to_str());
        if value("--state") != Some("resume") {
            return Err("expected --state resume".into());
        }
        let root = flags
            .get("--repository")
            .map(PathBuf::from)
            .unwrap_or(env::current_dir()?)
            .canonicalize()?;
        let artifact = std::path::absolute(
            flags
                .get("--artifact-directory")
                .ok_or("missing checkpoint directory")?,
        )?;
        let anchor = value("--anchor").unwrap_or_default();
        if !restoring && !hex(anchor, 40) {
            return Err("checkpoint packing requires a fixed dev history anchor".into());
        }
        let index = if restoring {
            Some(artifact.join("index.json"))
        } else {
            flags.get("--index").map(std::path::absolute).transpose()?
        };
        let previous_attempt = value("--previous-attempt").unwrap_or_default();
        if index.is_some() && !decimal(previous_attempt) {
            return Err("prior checkpoint requires its producing attempt".into());
        }
        let reference = env("GITHUB_REF");
        let scenario = env("STRATALINT_SHARD_VERIFICATION");
        let manual = manual();
        let dispatch = manual
            && env("GITHUB_WORKFLOW_REF")
                == format!(
                    "{}/.github/workflows/ci-publication-verify.yml@{}",
                    env("GITHUB_REPOSITORY"),
                    reference
                );
        let allowed = authorize(
            env("GITHUB_REF_PROTECTED") == "true",
            reference
                .strip_prefix("refs/heads/integration-ci-")
                .and_then(|s| s.strip_suffix("-tests"))
                .is_some_and(|s| {
                    !s.is_empty()
                        && s.bytes()
                            .all(|c| c.is_ascii_alphanumeric() || b"._/-".contains(&c))
                }),
            matches!(scenario.as_str(), "release-none" | "release-partial"),
            env("STRATALINT_CACHE_WRITES") == "true",
            env("GITHUB_EVENT_NAME") == "push",
            dispatch,
        );
        if !allowed {
            return Err(
                "checkpoint artifacts require a protected cold Release verification run".into(),
            );
        }

        let output = env::var_os("GITHUB_OUTPUT")
            .filter(|path| !path.is_empty())
            .map(std::path::absolute)
            .transpose()?;
        let _installation = installation_guard(&root)?;
        // The command runs in its own process. The shared graph reader resolves
        // Git, Lean and registered source paths from the selected checkout.
        env::set_current_dir(&root)?;
        let identity = binding(&root)?;
        let run = env("GITHUB_RUN_ID");
        let attempt = env("GITHUB_RUN_ATTEMPT");
        if identity["verification"] != json!({"scenario":scenario,"run":run})
            || !decimal(&attempt)
            || !decimal(&run)
        {
            return Err("checkpoint source observation mismatch".into());
        }
        let owner =
            json!({"run":run,"attempt":attempt,"ref":reference,"commit":identity["source_commit"]});
        let previous_run = value("--previous-run").unwrap_or(&run);
        let prior = if let Some(index) = index {
            let mut prior_binding = identity.clone();
            prior_binding["verification"]["run"] = json!(previous_run);
            let mut prior_owner = owner.clone();
            prior_owner["run"] = json!(previous_run);
            prior_owner["attempt"] = json!(previous_attempt);
            let record = read(&index, &prior_binding)?;
            if record.is_null()
                || !predecessor(
                    decimal(previous_run) && decimal(previous_attempt),
                    record["owner"] == prior_owner,
                    record["state"] == "resume" && record["binding"] == prior_binding,
                    !entries(&record, false)?.is_empty(),
                    previous_run == run,
                    earlier(previous_attempt.as_bytes(), attempt.as_bytes()),
                    manual,
                )
            {
                return Err("cold Release checkpoint has a different run or attempt".into());
            }
            record
        } else {
            Value::Null
        };
        with_output(output.as_deref(), || {
            if restoring {
                return restore_checkpoint(&root, &artifact, &prior);
            }
            let _cache = cache_guard(&root, true)?;
            pack(&root, &artifact, anchor, &identity, &owner, &prior, allowed)
        })
    }

    pub fn run(args: &[OsString]) -> ExitCode {
        match run_checkpoint(args) {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("{error}");
                ExitCode::FAILURE
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::module_promotion::runtime::Scratch;
        use std::os::unix::fs::symlink;

        #[test]
        fn attempt_order_matches_the_original_string_comparison() {
            let mut values = vec![String::new()];
            for width in 1..=3 {
                for n in 0..10usize.pow(width as u32) {
                    values.push(format!("{n:0width$}"));
                }
            }
            values.extend(["-1", "1 ", "0x9", "0\u{ff10}"].map(str::to_owned));
            values.extend(["9".repeat(5000), "0".repeat(5000), "1".repeat(5001)]);
            for previous in &values {
                for current in &values {
                    let trimmed = current.trim_start_matches('0');
                    let expected = previous.len() < trimmed.len()
                        || (previous.len() == trimmed.len() && previous.as_str() < trimmed);
                    assert_eq!(
                        earlier(previous.as_bytes(), current.as_bytes()),
                        expected,
                        "{previous:?} vs {current:?}"
                    );
                }
            }
        }

        #[test]
        fn attempt_order_only_authorizes_same_run_predecessors() {
            let allowed = |prior: &str, same_run, dispatch| {
                predecessor(
                    decimal(prior),
                    true,
                    true,
                    true,
                    same_run,
                    earlier(prior.as_bytes(), b"0010"),
                    dispatch,
                )
            };
            assert!(allowed("9", true, false));
            assert!(!allowed("10", true, true));
            assert!(!allowed("09", true, true));
            assert!(!allowed("9", false, false));
            assert!(allowed("11", false, true));
        }

        #[test]
        fn report_only_restore_needs_no_lake_or_payload() -> Result<()> {
            let tmp = Scratch::named(&env::temp_dir(), "checkpoint-report-only")?;
            let root = &tmp.0;
            symlink("missing", root.join(".lake"))?;
            let artifact = root.join("absent-artifact");
            let mut prior = json!({"entries": {"report": "a".repeat(64)}});
            assert!(!entries(&prior, false)?.is_empty());
            assert_eq!(restore_checkpoint(root, &artifact, &prior)?, 0);
            prior["entries"]["extras"] = json!("b".repeat(64));
            assert_eq!(
                restore_checkpoint(root, &artifact, &prior)
                    .unwrap_err()
                    .to_string(),
                "Actions shards require a private build"
            );
            Ok(())
        }

        #[test]
        fn output_must_open_before_changes_and_only_records_success() -> Result<()> {
            let tmp = Scratch::named(&env::temp_dir(), "checkpoint-output")?;
            assert!(with_output(Some(&tmp.0), || panic!("operation started")).is_err());
            let path = tmp.0.join("output");
            let opened = tmp.0.join("original");
            fs::write(&path, "existing=1\n")?;
            assert!(with_output(Some(&path), || Err("operation failed".into())).is_err());
            assert_eq!(fs::read_to_string(&path)?, "existing=1\n");
            with_output(Some(&path), || {
                fs::rename(&path, &opened)?;
                fs::create_dir(&path)?;
                Ok(0)
            })?;
            assert_eq!(fs::read_to_string(opened)?, "existing=1\navailable=0\n");
            Ok(())
        }
    }
}
