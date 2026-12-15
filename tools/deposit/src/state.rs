use crate::policy::Membership;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures match result {
    Membership::Present => readable && found && valid,
    Membership::Absent => readable && !found && !valid,
    Membership::Failed(code) => code == 2 && (!readable || found != valid),
}))]
pub fn state_membership(readable: bool, found: bool, valid: bool) -> Membership {
    match (readable, found, valid) {
        (true, true, true) => Membership::Present,
        (true, false, false) => Membership::Absent,
        _ => Membership::Failed(2),
    }
}

mod measurement;
#[cfg(not(verus_keep_ghost))]
pub use measurement::{check_batch, measure};
#[cfg(not(verus_keep_ghost))]
pub(crate) use reader::{address, standard_axiom};
#[cfg(not(verus_keep_ghost))]
pub use reader::{apply_add, apply_repin, membership, prepare};

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (!registered || (changed && (strict || (repin && shared))))
))]
fn needs_measurement(
    registered: bool,
    changed: bool,
    strict: bool,
    repin: bool,
    shared: bool,
) -> bool {
    if !registered {
        true
    } else if !changed {
        false
    } else {
        strict || (repin && shared)
    }
}

#[cfg(test)]
#[test]
fn measurement_modes() {
    for mask in 0..32 {
        let [registered, changed, strict, repin, shared] =
            [1, 2, 4, 8, 16].map(|bit| mask & bit != 0);
        let expected = if repin {
            !registered || changed && (strict || shared)
        } else {
            !registered || changed && strict
        };
        assert_eq!(
            needs_measurement(registered, changed, strict, repin, shared),
            expected
        );
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (mathlib_only || !previously_measured || measured)
))]
pub fn measurement_retained(mathlib_only: bool, previously_measured: bool, measured: bool) -> bool {
    mathlib_only || !previously_measured || measured
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (selected && registered && canonical && matches_previous)
))]
pub fn repin_allowed(
    selected: bool,
    registered: bool,
    canonical: bool,
    matches_previous: bool,
) -> bool {
    selected && registered && canonical && matches_previous
}

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq))]
pub enum Action {
    Conflict,
    Unchanged,
    Add,
    Update,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures match result {
    Action::Conflict => !authenticated || !matches_previous,
    Action::Unchanged => authenticated && matches_previous && exists && identical,
    Action::Add => authenticated && matches_previous && !exists,
    Action::Update => authenticated && matches_previous && exists && !identical,
}))]
pub fn write_action(
    authenticated: bool,
    matches_previous: bool,
    exists: bool,
    identical: bool,
) -> Action {
    if !authenticated || !matches_previous {
        Action::Conflict
    } else if !exists {
        Action::Add
    } else if identical {
        Action::Unchanged
    } else {
        Action::Update
    }
}

#[cfg(not(verus_keep_ghost))]
mod reader {
    use super::{state_membership, write_action, Action, Membership};
    use serde::{Deserialize, Serialize};
    use std::fs;
    use std::io::{self, Write};
    use std::path::Path;

    #[derive(Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    struct Record {
        statement_id: String,
        declarations: Vec<Declaration>,
    }

    #[derive(Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    pub(super) struct Declaration {
        pub(super) declaration_name_key: String,
        pub(super) kind: String,
        #[serde(skip_serializing_if = "Option::is_none")]
        pub(super) libraries: Option<Vec<String>>,
        #[serde(skip_serializing_if = "Option::is_none")]
        pub(super) axioms: Option<Vec<String>>,
        #[serde(skip_serializing_if = "Option::is_none")]
        pub(super) strict_omega: Option<Measurement>,
    }

    #[derive(Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    pub(super) struct Measurement {
        declaration_name_key: String,
        kind: String,
        statement_type_address: String,
        pub(super) official_statement_type_address: String,
        libraries: Vec<String>,
        axioms: Vec<String>,
    }

    pub(crate) fn address(s: &str) -> bool {
        s.strip_prefix("sha256:").is_some_and(|hex| {
            hex.len() == 64
                && hex
                    .bytes()
                    .all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase())
        })
    }

    // Lean names nest from the last component inward. String lengths count UTF-8 bytes.
    fn name(key: &str) -> bool {
        let mut rest = key;
        let mut tags = Vec::new();
        while rest.starts_with("ns(") || rest.starts_with("nn(") {
            if tags.len() == 256 {
                return false;
            }
            tags.push(rest.starts_with("ns("));
            rest = &rest[3..];
        }
        if tags.is_empty() || !rest.starts_with("n0") {
            return false;
        }
        rest = &rest[2..];
        for string in tags.into_iter().rev() {
            let Some(part) = rest.strip_prefix(',') else {
                return false;
            };
            let digits = part.bytes().take_while(u8::is_ascii_digit).count();
            if digits == 0 || digits > 1 && part.starts_with('0') {
                return false;
            }
            rest = &part[digits..];
            if string {
                let Ok(length) = part[..digits].parse::<usize>() else {
                    return false;
                };
                let Some(suffix) = rest.strip_prefix(':').and_then(|s| s.get(length..)) else {
                    return false;
                };
                rest = suffix;
            }
            let Some(next) = rest.strip_prefix(')') else {
                return false;
            };
            rest = next;
        }
        rest.is_empty()
    }

    fn ordered(values: &[String]) -> bool {
        values
            .iter()
            .all(|s| !s.trim().is_empty() && !s.chars().any(char::is_control))
            && values
                .windows(2)
                .all(|pair| pair[0].encode_utf16().cmp(pair[1].encode_utf16()).is_lt())
    }

    pub(crate) fn standard_axiom(name: &str) -> bool {
        matches!(name, "Classical.choice" | "Quot.sound" | "propext")
    }

    fn admitted(axioms: &[String]) -> bool {
        ordered(axioms) && axioms.iter().all(|s| standard_axiom(s))
    }

    impl Declaration {
        pub(super) fn valid(&self) -> bool {
            name(&self.declaration_name_key)
                && matches!(
                    self.kind.as_str(),
                    "axiom"
                        | "constructor"
                        | "def"
                        | "inductive"
                        | "opaque"
                        | "quotient"
                        | "recursor"
                        | "theorem"
                )
                && self.libraries.as_deref().is_none_or(ordered)
                && self
                    .axioms
                    .as_deref()
                    .is_none_or(|a| admitted(a) && (a.len() < 3 || self.libraries.is_some()))
                && self.strict_omega.as_ref().is_none_or(|m| {
                    self.libraries.is_some()
                        && self.axioms.is_some()
                        && m.declaration_name_key == self.declaration_name_key
                        && m.kind == self.kind
                        && address(&m.statement_type_address)
                        && address(&m.official_statement_type_address)
                        && ordered(&m.libraries)
                        && admitted(&m.axioms)
                })
        }
    }

    // FrozenStateRecord.Encode uses the default System.Text.Json encoder.
    struct GoldenJson;

    impl serde_json::ser::Formatter for GoldenJson {
        fn write_string_fragment<W: ?Sized + Write>(
            &mut self,
            w: &mut W,
            s: &str,
        ) -> io::Result<()> {
            for unit in s.encode_utf16() {
                if (0x20..=0x7e).contains(&unit) && !b"&'<>+\x60".contains(&(unit as u8)) {
                    w.write_all(&[unit as u8])?;
                } else {
                    write!(w, "\\u{unit:04X}")?;
                }
            }
            Ok(())
        }

        fn write_char_escape<W: ?Sized + Write>(
            &mut self,
            w: &mut W,
            escape: serde_json::ser::CharEscape,
        ) -> io::Result<()> {
            if matches!(escape, serde_json::ser::CharEscape::Quote) {
                w.write_all(br"\u0022")
            } else {
                serde_json::ser::CompactFormatter.write_char_escape(w, escape)
            }
        }
    }

    fn decode(bytes: &[u8]) -> Option<Record> {
        let record = serde_json::from_slice::<Record>(bytes).ok()?;
        if !address(&record.statement_id)
            || !record.declarations.iter().all(Declaration::valid)
            || !record.declarations.windows(2).all(|pair| {
                let [a, b] = pair else { return false };
                a.declaration_name_key
                    .encode_utf16()
                    .cmp(b.declaration_name_key.encode_utf16())
                    .then_with(|| a.kind.cmp(&b.kind))
                    .is_lt()
            })
        {
            return None;
        }
        (encode(&record).ok()? == bytes).then_some(record)
    }

    fn encode(record: &Record) -> Result<Vec<u8>, serde_json::Error> {
        let mut encoded = Vec::new();
        record.serialize(&mut serde_json::Serializer::with_formatter(
            &mut encoded,
            GoldenJson,
        ))?;
        encoded.push(b'\n');
        Ok(encoded)
    }

    fn valid(bytes: &[u8]) -> bool {
        decode(bytes).is_some()
    }

    fn relative_path(module: &str) -> io::Result<String> {
        let Some(stem) = module.strip_suffix(".lean") else {
            return Err(io::Error::other("expected Lean module"));
        };
        if !stem.split('/').all(|s| {
            s.as_bytes().first().is_some_and(u8::is_ascii_uppercase)
                && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
        }) {
            return Err(io::Error::other("invalid module path"));
        }
        Ok(format!("Golden/Frozen/state/{module}.json"))
    }

    fn read(root: &Path, module: &str) -> io::Result<Option<Vec<u8>>> {
        let relative = relative_path(module)?;
        let mut path = root.to_path_buf();
        for part in Path::new(&relative).components() {
            path.push(part);
            let metadata = match fs::symlink_metadata(&path) {
                Ok(m) => m,
                Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
                Err(e) => return Err(e),
            };
            if path == root.join(&relative) {
                if !metadata.is_file() {
                    return Err(io::Error::other("expected a regular state file"));
                }
            } else if !metadata.is_dir() {
                return Err(io::Error::other("expected a plain directory"));
            }
        }
        fs::read(path).map(Some)
    }

    #[derive(Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    struct Plan {
        module: String,
        #[serde(default)]
        mathlib_only: bool,
        previous: Option<String>,
        candidate: String,
    }

    mod planning;
    pub use planning::prepare;

    fn check_measurements(
        module: &str,
        mathlib_only: bool,
        old: &Record,
        new: &Record,
    ) -> io::Result<()> {
        let measured: std::collections::BTreeSet<_> = old
            .declarations
            .iter()
            .filter(|d| d.strict_omega.is_some())
            .map(|d| (&d.declaration_name_key, &d.kind))
            .collect();
        for declaration in &new.declarations {
            let identity = (&declaration.declaration_name_key, &declaration.kind);
            if !super::measurement_retained(
                mathlib_only,
                measured.contains(&identity),
                declaration.strict_omega.is_some(),
            ) {
                return Err(io::Error::other(format!(
                    "selector {module} update would discard strict_omega measurement"
                )));
            }
        }
        Ok(())
    }

    fn ensure_directory(path: &Path) -> io::Result<()> {
        match fs::create_dir(path) {
            Ok(()) => Ok(()),
            Err(e)
                if e.kind() == io::ErrorKind::AlreadyExists
                    && fs::symlink_metadata(path)?.is_dir() =>
            {
                Ok(())
            }
            Err(e) => Err(e),
        }
    }

    fn write_guard(root: &Path) -> io::Result<fs::File> {
        let lake = root.join(".lake");
        ensure_directory(&lake)?;
        let guard = lake.join("frozen-state-write.lock");
        match fs::symlink_metadata(&guard) {
            Ok(info) if !info.is_file() => {
                return Err(io::Error::other("invalid frozen state lock"))
            }
            Err(error) if error.kind() != io::ErrorKind::NotFound => return Err(error),
            _ => {}
        }
        let lock = fs::OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(guard)?;
        lock.try_lock().map_err(io::Error::other)?;
        Ok(lock)
    }

    fn stage(directory: &Path, bytes: &[u8]) -> io::Result<tempfile::NamedTempFile> {
        use std::os::unix::fs::PermissionsExt;
        let mut temp = tempfile::Builder::new()
            .permissions(fs::Permissions::from_mode(0o666))
            .tempfile_in(directory)?;
        temp.write_all(bytes)?;
        temp.as_file().sync_all()?;
        Ok(temp)
    }

    pub fn apply_add(root: &Path, module: &str, payload: &[u8]) -> io::Result<Action> {
        let plan: Plan = serde_json::from_slice(payload)?;
        let relative = relative_path(module)?;
        let candidate = plan.candidate.as_bytes();
        let previous = plan.previous.as_deref().map(str::as_bytes);
        let _lock = write_guard(root)?;
        let current = read(root, module)?;
        let old = previous.and_then(decode);
        let new = decode(candidate);
        let authenticated =
            module == plan.module && new.is_some() && (previous.is_none() || old.is_some());
        let action = write_action(
            authenticated,
            current.as_deref() == previous,
            current.is_some(),
            previous == Some(candidate),
        );
        match action {
            Action::Conflict => {
                return Err(io::Error::other(format!(
                    "invalid or stale frozen state for {module}"
                )))
            }
            Action::Unchanged => return Ok(action),
            Action::Add => {}
            Action::Update => {
                check_measurements(module, plan.mathlib_only, &old.unwrap(), &new.unwrap())?
            }
        }
        let mut directory = root.to_path_buf();
        for part in Path::new(&relative).parent().unwrap().components() {
            directory.push(part);
            ensure_directory(&directory)?;
        }
        let temp = stage(&directory, candidate)?;
        let destination = root.join(relative);
        if matches!(action, Action::Add) {
            temp.persist_noclobber(destination)?;
        } else {
            temp.persist(destination)?;
        }
        Ok(action)
    }

    pub fn apply_repin(root: &Path, modules: &[&str], payload: &[u8]) -> io::Result<usize> {
        use std::collections::BTreeSet;
        use std::os::unix::fs::MetadataExt;
        let plans: Vec<Plan> = serde_json::from_slice(payload)?;
        let selected: BTreeSet<_> = modules.iter().copied().collect();
        if selected.is_empty() || selected.len() != modules.len() || plans.len() != modules.len() {
            return Err(io::Error::other("invalid re-pin selection"));
        }
        let _lock = write_guard(root)?;
        let mut files = BTreeSet::new();
        let mut writes = Vec::new();
        for (module, plan) in selected.into_iter().zip(plans) {
            let current = read(root, module)?;
            let previous = plan.previous.as_deref().map(str::as_bytes);
            let candidate = plan.candidate.as_bytes();
            let old = previous.and_then(decode);
            let new = decode(candidate);
            if !super::repin_allowed(
                module == plan.module,
                current.is_some(),
                old.is_some() && new.is_some(),
                current.as_deref() == previous,
            ) {
                return Err(io::Error::other(format!(
                    "invalid or stale re-pin for {module}"
                )));
            }
            let path = root.join(relative_path(module)?);
            let meta = fs::symlink_metadata(&path)?;
            if !meta.is_file() || !files.insert((meta.dev(), meta.ino())) {
                return Err(io::Error::other(format!(
                    "invalid re-pin file for {module}"
                )));
            }
            let prior = previous.unwrap();
            if prior != candidate {
                check_measurements(module, plan.mathlib_only, &old.unwrap(), &new.unwrap())?;
                let dir = path.parent().unwrap();
                writes.push((stage(dir, candidate)?, stage(dir, prior)?, path));
            }
        }
        commit_repins(writes)
    }

    type RepinWrite = (
        tempfile::NamedTempFile,
        tempfile::NamedTempFile,
        std::path::PathBuf,
    );

    // Both versions are staged before the first rename so rollback needs no new files.
    fn commit_repins(writes: Vec<RepinWrite>) -> io::Result<usize> {
        let mut written: Vec<(tempfile::NamedTempFile, std::path::PathBuf)> = Vec::new();
        for (candidate, backup, path) in writes {
            if let Err(error) = candidate.persist(&path) {
                let mut message = format!("failed to update {}: {error}", path.display());
                for (prior, destination) in written.into_iter().rev() {
                    if let Err(failure) = prior.persist(&destination) {
                        let retained = failure.file.into_temp_path().keep();
                        message.push_str(&format!(
                            "; restore {} failed: {}, backup {retained:?}",
                            destination.display(),
                            failure.error
                        ));
                    }
                }
                return Err(io::Error::other(message));
            }
            written.push((backup, path));
        }
        Ok(written.len())
    }

    pub fn membership(root: &Path, module: &str) -> Membership {
        let outcome = match read(root, module) {
            Ok(Some(bytes)) => state_membership(true, true, valid(&bytes)),
            Ok(None) => state_membership(true, false, false),
            Err(error) => {
                eprintln!("LEDGER_FROZEN_INVALID {module}: {error}");
                return state_membership(false, false, false);
            }
        };
        if matches!(outcome, Membership::Failed(_)) {
            eprintln!("LEDGER_FROZEN_INVALID malformed Golden state for {module}");
        }
        outcome
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        fn record(declarations: &str) -> String {
            format!(
                "{{\"statement_id\":\"sha256:{}\",\"declarations\":[{declarations}]}}\n",
                "a".repeat(64)
            )
        }

        #[test]
        fn apply_add_checks_snapshot_and_keeps_unchanged_records() {
            use std::os::unix::fs::MetadataExt;
            let dir = tempfile::tempdir().unwrap();
            let root = dir.path();
            let module = "D5/A.lean";
            let path = root.join(relative_path(module).unwrap());
            let first = record("");
            let second = first.replace(&"a".repeat(64), &"b".repeat(64));
            let plan = |old: Option<&str>, new: &str| {
                serde_json::to_vec(
                    &serde_json::json!({"module":module,"previous":old,"candidate":new}),
                )
                .unwrap()
            };
            let apply = |old: Option<&str>, new: &str| apply_add(root, module, &plan(old, new));
            assert!(apply(None, "{}").is_err());
            assert!(apply_add(root, "D5/B.lean", &plan(None, &first)).is_err());
            assert!(!path.exists());
            assert_eq!(apply(None, &first).unwrap(), Action::Add);
            assert_eq!(fs::read_to_string(&path).unwrap(), first);
            let inode = fs::metadata(&path).unwrap().ino();
            assert!(apply(None, &second).is_err());
            assert_eq!(apply(Some(&first), &first).unwrap(), Action::Unchanged);
            assert_eq!(fs::metadata(&path).unwrap().ino(), inode);
            let lock = fs::File::open(root.join(".lake/frozen-state-write.lock")).unwrap();
            lock.try_lock().unwrap();
            assert!(apply(Some(&first), &second).is_err());
            assert_eq!(fs::read_to_string(&path).unwrap(), first);
            drop(lock);
            assert_eq!(apply(Some(&first), &second).unwrap(), Action::Update);
            assert!(apply(Some(&first), &first).is_err());
            assert_eq!(fs::read_to_string(&path).unwrap(), second);
            assert_eq!(fs::read_dir(path.parent().unwrap()).unwrap().count(), 1);
        }

        #[test]
        fn repin_validates_the_whole_selection_before_writing() {
            let dir = tempfile::tempdir().unwrap();
            let root = dir.path();
            let a = "D5/A.lean";
            let b = "D5/B.lean";
            let first = record("");
            let second = first.replace(&"a".repeat(64), &"b".repeat(64));
            let item = |module: &str, old: &str, new: &str| serde_json::json!({"module":module,"previous":old,"candidate":new});
            let change = item(a, &first, &second);
            let keep = item(b, &first, &first);
            let run = |modules: &[&str], entries: &[serde_json::Value]| {
                apply_repin(root, modules, &serde_json::to_vec(entries).unwrap())
            };
            for module in [a, b] {
                let path = root.join(relative_path(module).unwrap());
                fs::create_dir_all(path.parent().unwrap()).unwrap();
                fs::write(path, &first).unwrap();
            }
            let entries = [change.clone(), keep.clone()];
            assert!(run(&[a, a], &entries).is_err());
            assert!(run(&[a, b], &[change.clone()]).is_err());
            for invalid in [
                change.clone(),
                item(b, &second, &first),
                item(b, &first, "{}"),
                item("D5/C.lean", &first, &first),
            ] {
                assert!(run(&[a, b], &[change.clone(), invalid]).is_err());
                assert_eq!(read(root, a).unwrap().unwrap(), first.as_bytes());
            }
            let lock = write_guard(root).unwrap();
            assert!(run(&[a, b], &entries).is_err());
            drop(lock);
            assert_eq!(run(&[b, a], &entries).unwrap(), 1);
            assert_eq!(read(root, a).unwrap().unwrap(), second.as_bytes());
            assert_eq!(read(root, b).unwrap().unwrap(), first.as_bytes());
            assert_eq!(run(&[a, b], &[item(a, &second, &second), keep]).unwrap(), 0);
            assert!(run(&[a, b], &entries).is_err());
        }

        #[test]
        fn late_rename_failure_restores_prior_records() {
            let dir = tempfile::tempdir().unwrap();
            let root = dir.path();
            let first = root.join("A");
            fs::write(&first, b"old").unwrap();
            let write = |path| {
                (
                    stage(root, b"new").unwrap(),
                    stage(root, b"old").unwrap(),
                    path,
                )
            };
            let bad = root.join("B");
            fs::create_dir(&bad).unwrap();
            assert!(commit_repins(vec![write(first.clone()), write(bad.clone())]).is_err());
            assert_eq!(fs::read(first).unwrap(), b"old");
            assert!(bad.is_dir());
            assert_eq!(fs::read_dir(root).unwrap().count(), 2);
        }

        #[test]
        fn prepared_state_never_writes_through_a_link() {
            let dir = tempfile::tempdir().unwrap();
            let outside = tempfile::tempdir().unwrap();
            let module = "D5/A.lean";
            let plan = serde_json::to_vec(
                &serde_json::json!({"module":module,"previous":null,"candidate":record("")}),
            )
            .unwrap();
            let lake = dir.path().join(".lake");
            fs::create_dir(&lake).unwrap();
            let guard = lake.join("frozen-state-write.lock");
            std::os::unix::fs::symlink(outside.path().join("missing"), &guard).unwrap();
            assert!(apply_add(dir.path(), module, &plan).is_err());
            fs::remove_file(guard).unwrap();
            std::os::unix::fs::symlink(outside.path(), dir.path().join("Golden")).unwrap();
            assert!(apply_add(dir.path(), module, &plan).is_err());
            assert_eq!(fs::read_dir(outside.path()).unwrap().count(), 0);
        }

        #[test]
        fn encoded_names_and_measurements() {
            let item = r#"{"declaration_name_key":"ns(nn(n0,2),2:\u03B1)","kind":"theorem","libraries":["A","B"],"axioms":["propext"]}"#;
            assert!(valid(record(item).as_bytes()));
            for invalid in [
                item.replace("2:", "1:"),
                item.replace(",2)", ",02)"),
                item.replace("theorem", "unknown"),
                item.replace("propext", "sorryAx"),
                item.replace("\"A\",\"B\"", "\"B\",\"A\""),
                item.replace("03B1", "03b1"),
                item.replace("\"kind\":", "\"kind\":\"def\",\"kind\":"),
                format!("{item},{item}"),
            ] {
                assert!(!valid(record(&invalid).as_bytes()), "{invalid}");
            }
            assert!(!valid(record("").trim_end().as_bytes()));
            assert!(!valid(record("").replace("[]", "null").as_bytes()));
        }

        fn measured_declaration() -> String {
            r#"{"declaration_name_key":"ns(n0,1:A)","kind":"def","libraries":[],"axioms":[],"strict_omega":{"declaration_name_key":"ns(n0,1:A)","kind":"def","statement_type_address":"HASH","official_statement_type_address":"HASH","libraries":[],"axioms":[]}}"#
            .replace("HASH", &format!("sha256:{}", "a".repeat(64)))
        }

        const BARE: &str = r#"{"declaration_name_key":"ns(n0,1:A)","kind":"def"}"#;

        #[test]
        fn add_retains_the_same_name_and_kind_even_for_legacy_plans() {
            let dir = tempfile::tempdir().unwrap();
            let root = dir.path();
            let module = "D5/A.lean";
            let path = root.join(relative_path(module).unwrap());
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            let measured = measured_declaration();
            let previous = record(&measured);
            let candidate = record(BARE);
            fs::write(&path, &previous).unwrap();
            let mut plan =
                serde_json::json!({"module":module,"previous":previous,"candidate":candidate});
            let apply = |plan: &serde_json::Value| {
                apply_add(root, module, &serde_json::to_vec(plan).unwrap())
            };
            assert_eq!(
                apply(&plan).unwrap_err().to_string(),
                "selector D5/A.lean update would discard strict_omega measurement"
            );
            assert_eq!(fs::read_to_string(&path).unwrap(), previous);
            plan["mathlib_only"] = true.into();
            assert_eq!(apply(&plan).unwrap(), Action::Update);
            assert_eq!(fs::read_to_string(&path).unwrap(), candidate);
            plan["mathlib_only"] = false.into();
            for declaration in [
                String::new(),
                BARE.replace("def", "theorem"),
                BARE.replace("1:A", "1:B"),
                measured.replace(&"a".repeat(64), &"b".repeat(64)),
            ] {
                fs::write(&path, &previous).unwrap();
                plan["candidate"] = record(&declaration).into();
                assert_eq!(apply(&plan).unwrap(), Action::Update);
            }
        }

        #[test]
        fn repin_rejects_measurement_loss_before_committing_any_module() {
            let dir = tempfile::tempdir().unwrap();
            let root = dir.path();
            let modules = ["D5/A.lean", "D5/B.lean"];
            let previous = record(&measured_declaration());
            let candidate = record(BARE);
            let mut plans = Vec::new();
            for module in modules {
                let path = root.join(relative_path(module).unwrap());
                fs::create_dir_all(path.parent().unwrap()).unwrap();
                fs::write(path, &previous).unwrap();
                plans.push(serde_json::json!({"module":module,"previous":previous,
                    "candidate":candidate,"mathlib_only":module == modules[0]}));
            }
            let apply = |plans: &[serde_json::Value]| {
                apply_repin(root, &modules, &serde_json::to_vec(plans).unwrap())
            };
            assert_eq!(
                apply(&plans).unwrap_err().to_string(),
                "selector D5/B.lean update would discard strict_omega measurement"
            );
            for module in modules {
                assert_eq!(read(root, module).unwrap().unwrap(), previous.as_bytes());
            }
            plans[1]["mathlib_only"] = true.into();
            assert_eq!(apply(&plans).unwrap(), 2);
            for module in modules {
                assert_eq!(read(root, module).unwrap().unwrap(), candidate.as_bytes());
            }
        }

        #[test]
        fn strict_measurement_requires_matching_identity() {
            let item = measured_declaration();
            assert!(valid(record(&item).as_bytes()));
            assert!(!valid(record(&item.replacen("1:A", "1:B", 1)).as_bytes()));
            assert!(!valid(
                record(&item.replacen("\"libraries\":[],", "", 1)).as_bytes()
            ));
        }

        #[test]
        fn missing_invalid_and_symlinked_states() {
            let temp = tempfile::tempdir().unwrap();
            let root = temp.path();
            let module = "D5/Test.lean";
            assert_eq!(membership(root, module), Membership::Absent);
            assert_eq!(membership(root, "D5/../Test.lean"), Membership::Failed(2));
            let file = root.join("Golden/Frozen/state/D5/Test.lean.json");
            fs::create_dir_all(file.parent().unwrap()).unwrap();
            fs::write(&file, record("")).unwrap();
            assert_eq!(membership(root, module), Membership::Present);
            fs::write(&file, "{}\n").unwrap();
            assert_eq!(membership(root, module), Membership::Failed(2));
            fs::remove_file(&file).unwrap();
            std::os::unix::fs::symlink("missing", &file).unwrap();
            assert_eq!(membership(root, module), Membership::Failed(2));
        }

        #[test]
        #[ignore = "requires a host checkout in GOLDEN_HOST"]
        fn host_corpus() {
            let root = std::path::PathBuf::from(std::env::var_os("GOLDEN_HOST").unwrap());
            let paths = std::process::Command::new("git")
                .current_dir(&root)
                .args(["ls-files", "-z", "--", "Golden/Frozen/state"])
                .output()
                .unwrap();
            assert!(paths.status.success());
            let mut count = 0;
            let mut invalid = Vec::new();
            for path in std::str::from_utf8(&paths.stdout)
                .unwrap()
                .split_terminator('\0')
            {
                let module = path
                    .strip_prefix("Golden/Frozen/state/")
                    .unwrap()
                    .strip_suffix(".json")
                    .unwrap();
                if membership(&root, module) != Membership::Present {
                    invalid.push(path);
                }
                count += 1;
            }
            eprintln!("Golden records: {count}, invalid: {}", invalid.len());
            assert!(count > 0 && invalid.is_empty(), "{invalid:?}");
        }
    }
}
