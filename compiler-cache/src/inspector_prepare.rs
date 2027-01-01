//! Prepare Lake's shared input table from the current checkout. Each module
//! traces its own canonical JSON string, including its terminating newline.
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (count == 9 && lengths.len() == 9 && key@ == path@ &&
        forall|j:int| 0 <= j < lengths.len() ==> (#[trigger] lengths@[j]) > 0),
))]
fn complete(count: usize, lengths: &[usize], key: &[u8], path: &[u8]) -> bool {
    if count != 9 || lengths.len() != 9 || !crate::publication_policy::equal_bytes(key, path) {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= lengths.len(), forall|j:int| 0 <= j < i ==> (#[trigger] lengths@[j]) > 0,
        decreases lengths.len() - i,
    ))]
    while i < lengths.len() {
        if lengths[i] == 0 {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (expected@ == "sha256:".spec_bytes() + actual@),
))]
fn bound(expected: &[u8], actual: &[u8]) -> bool {
    let matched = crate::publication_policy::joined(expected, "sha256:".as_bytes(), actual);
    #[cfg(verus_keep_ghost)]
    proof! {
        let prefix = "sha256:".spec_bytes();
        if matched {
            assert(expected@ =~= prefix + actual@);
        } else if expected@ == prefix + actual@ {
            assert(expected@.subrange(0, prefix.len() as int) =~= prefix);
            assert(expected@.subrange(prefix.len() as int, expected@.len() as int) =~= actual@);
        }
    }
    matched
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (forall|j:int| 0 <= j < data.len() ==> (#[trigger] data@[j]) < 128),
))]
fn ascii_record(data: &[u8]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= data.len(), forall|j:int| 0 <= j < i ==> (#[trigger] data@[j]) < 128,
        decreases data.len() - i,
    ))]
    while i < data.len() {
        if data[i] >= 128 {
            return false;
        }
        i += 1;
    }
    true
}

// Both installed readers select a managed producer. Validate its declared
// inputs as data, without loading the assemblies or searching the checkout.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (absolute && regular),
))]
pub(crate) fn producer_path(absolute: bool, regular: bool) -> bool {
    absolute && regular
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (framework || frameworks || policy),
))]
fn producer_layout(framework: bool, frameworks: bool, policy: bool) -> bool {
    framework || frameworks || policy
}

#[cfg_attr(verus_keep_ghost, verus_spec(offset => ensures
    offset.is_some() == (header.len() == 64 && header@[0] == 77 && header@[1] == 90),
    offset.is_some() ==> offset.unwrap() as int ==
        header@[60] as int + 256 * header@[61] as int +
        65536 * header@[62] as int + 16777216 * header@[63] as int,
))]
fn pe_offset(header: &[u8]) -> Option<u64> {
    // DOS header (MZ) with a little-endian offset at 0x3c.
    if header.len() != 64 || header[0] != 0x4d || header[1] != 0x5a {
        return None;
    }
    Some(
        header[60] as u64
            + 256 * header[61] as u64
            + 65536 * header[62] as u64
            + 16777216 * header[63] as u64,
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (sig.len() == 4 && sig@[0] == 80 && sig@[1] == 69 && sig@[2] == 0 && sig@[3] == 0),
))]
fn pe_signature(sig: &[u8]) -> bool {
    sig.len() == 4 && sig[0] == 0x50 && sig[1] == 0x45 && sig[2] == 0 && sig[3] == 0
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn checked<E, F: Fn(usize) -> Result<(), E>>(check: F, i: usize) -> bool {
        exists|status: Result<(), E>| status is Ok && #[trigger] check.ensures((i,), status)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires forall|j:usize| j < count ==> #[trigger] check.requires((j,)),
    ensures match result {
        Ok(()) => forall|j:usize| j < count ==> #[trigger] checked(check, j),
        Err(e) => exists|i:usize| i < count && #[trigger] check.ensures((i,),Err::<(),E>(e))
            && forall|j:usize| j < i ==> #[trigger] checked(check, j),
    },
))]
fn check_each<E, F: Fn(usize) -> Result<(), E>>(count: usize, check: F) -> Result<(), E> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= count,
            forall|j:usize| j < count ==> #[trigger] check.requires((j,)),
            forall|j:usize| j < i ==> #[trigger] checked(check, j),
        decreases count - i,
    ))]
    while i < count {
        let result = check(i);
        result?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(result is Ok);
            assert(checked(check, i));
        }
        i += 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (ordered && registered is Some && registered.unwrap()@ == supplied@),
))]
fn member(ordered: bool, registered: Option<&[u8]>, supplied: &[u8]) -> bool {
    match registered {
        Some(path) => ordered && crate::publication_policy::equal_bytes(path, supplied),
        None => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Err) == (selected && duplicate),
    result is Ok ==> result.unwrap() == selected,
))]
fn keep_obligation(selected: bool, duplicate: bool) -> Result<bool, ()> {
    if selected && duplicate {
        Err(())
    } else {
        Ok(selected)
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::{
        inspector_rows::canonical_bytes,
        observer_io::digest,
        observer_io::io_message,
        observer_io::{catch_file_limit, close_file, ready},
        publication_policy::equal_bytes,
        report_glob::matches_glob,
        utility_snapshot::runtime::directory,
    };
    use rustix::{
        fs::{self, AtFlags, Mode, OFlags},
        io::Errno,
    };
    use serde_json::json;
    use serde_json::{Map, Value};
    use std::{
        collections::{BTreeMap, BTreeSet},
        fs::File,
        io::{Read, Seek, SeekFrom, Write},
        path::Path,
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    fn regular(dir: &File, name: &str) -> Result<Option<File>> {
        let flags = OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::CLOEXEC | OFlags::NONBLOCK;
        let file = match fs::openat(dir, name, flags, Mode::empty()) {
            Err(Errno::NOENT) => return Ok(None),
            other => File::from(other?),
        };
        if !file.metadata()?.is_file() {
            return Err(format!("expected regular file: {name}").into());
        }
        Ok(Some(file))
    }

    pub(crate) fn supplied(path: &Path) -> Result<Value> {
        if !path.is_absolute() {
            return Err("expected absolute Inspector input path".into());
        }
        let flags = OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::CLOEXEC | OFlags::NONBLOCK;
        let mut file = File::from(fs::open(path, flags, Mode::empty())?);
        if !file.metadata()?.is_file() {
            return Err("expected regular Inspector input".into());
        }
        let mut bytes = Vec::new();
        file.read_to_end(&mut bytes)?;
        crate::unique_json::decode(&bytes)
    }

    // The scope producer already checked roots and dependency closure. Bind
    // each scheduled row again to the current registration, in scope order.
    pub(crate) fn restrict(modules: &mut BTreeMap<String, String>, path: &Path) -> Result<()> {
        const INVALID: &str = "invalid scoped report membership";
        let scope = supplied(path)?;
        let rows = scope["modules"]
            .as_array()
            .filter(|r| !r.is_empty())
            .ok_or(INVALID)?;
        check_each(rows.len(), |i| -> Result<()> {
            let name = rows[i]["module"].as_str().ok_or(INVALID)?;
            let source = rows[i]["source_path"].as_str().ok_or(INVALID)?;
            let ordered = i == 0
                || rows[i - 1]["module"]
                    .as_str()
                    .is_some_and(|prev| prev < name);
            if !member(
                ordered,
                modules.get(name).map(String::as_bytes),
                source.as_bytes(),
            ) {
                return Err(INVALID.into());
            }
            Ok(())
        })?;
        let mut selected = BTreeMap::new();
        for row in rows {
            let name = row["module"].as_str().ok_or(INVALID)?;
            let (name, source) = modules.remove_entry(name).ok_or(INVALID)?;
            selected.insert(name, source);
        }
        *modules = selected;
        Ok(())
    }

    pub(crate) enum UtilityInput {
        Workspace(Value),
        Scoped(Value),
    }

    fn scoped_utilities(
        root: &File,
        modules: &BTreeMap<String, String>,
        input: Value,
    ) -> Result<Map<String, Value>> {
        let selected: BTreeSet<_> = modules.values().map(String::as_str).collect();
        let Value::Array(rows) = input else {
            return Err("utility input must be an array".into());
        };
        let mut utilities = Map::new();
        for row in rows {
            if !row.is_object() {
                return Err("expected a utility object".into());
            }
            let key = row["modulePath"].as_str().unwrap_or_default();
            if keep_obligation(selected.contains(key), utilities.contains_key(key))
                .map_err(|()| "duplicate utility obligation")?
            {
                // A later duplicate must not hide an earlier stale claim.
                validate_row(root, key, &row)?;
                utilities.insert(key.to_owned(), row);
            }
        }
        Ok(utilities)
    }

    fn validate(root: &File, utilities: &Map<String, Value>) -> Result<()> {
        // The workspace is keyed by unique source path. Checking modulePath
        // against that key also rules out duplicate obligations.
        for (key, row) in utilities {
            validate_row(root, key, row)?;
        }
        Ok(())
    }

    fn validate_row(root: &File, key: &str, row: &Value) -> Result<()> {
        let fields = [
            "modulePath",
            "claimGid",
            "claimModule",
            "claimSelector",
            "claimSourcePath",
            "claimSourceSha256",
            "resultGid",
            "resultModule",
            "resultSelector",
        ];
        let values = fields.map(|field| row[field].as_str().unwrap_or_default());
        if !complete(
            row.as_object().map_or(0, Map::len),
            &values.map(str::len),
            key.as_bytes(),
            values[0].as_bytes(),
        ) {
            return Err("incomplete or mismatched utility input".into());
        }
        let source = values[4];
        matches_glob(source, "")?;
        let (prefix, name) = source.rsplit_once('/').unwrap_or(("", source));
        let dir = directory(root, prefix)?.ok_or("missing claim directory")?;
        let file = regular(&dir, name)?.ok_or("missing claim source")?;
        if !bound(values[5].as_bytes(), digest(file)?.as_bytes()) {
            return Err("stale authoritative claim source".into());
        }
        Ok(())
    }

    fn table(
        modules: BTreeMap<String, String>,
        configs: Vec<String>,
        utilities: &Map<String, Value>,
    ) -> Result<Vec<u8>> {
        let mut records = Map::new();
        for (name, path) in &modules {
            let mut record = match utilities.get(path) {
                None => json!({"utilities":[], "claims":[], "source_path":path}),
                Some(u) => {
                    json!({"utilities":[u], "claims":[u["claimModule"]], "source_path":path})
                }
            };
            let bytes = canonical_bytes(&mut record, &[])?;
            if !ascii_record(&bytes) {
                return Err(format!("non-ASCII inspector record: {name}").into());
            }
            records.insert(name.clone(), Value::String(String::from_utf8(bytes)?));
        }
        let modules: Vec<_> = modules.into_keys().collect();
        canonical_bytes(
            &mut json!({"modules":modules,"configs":configs,"records":records}),
            &[],
        )
    }

    fn state(mut dir: File) -> Result<File> {
        for part in [".lake", "build", "lean-inspector"] {
            match fs::mkdirat(&dir, part, Mode::from_raw_mode(0o777)) {
                Ok(()) | Err(Errno::EXIST) => {}
                Err(e) => return Err(e.into()),
            }
            dir = directory(&dir, part)?.ok_or("missing inspector state directory")?;
        }
        Ok(dir)
    }

    fn write_changed(
        dir: &File,
        name: &str,
        bytes: &[u8],
        cancelled: &impl Fn() -> bool,
    ) -> Result<()> {
        if let Some(mut file) = regular(dir, name)? {
            let mut prior = Vec::new();
            file.read_to_end(&mut prior)?;
            if equal_bytes(&prior, bytes) {
                return Ok(());
            }
        }
        // Never truncate a restored hard link or reuse another writer's temporary file.
        let tmp = format!(".{name}.{}", uuid::Uuid::new_v4());
        let flags = OFlags::WRONLY | OFlags::CREATE | OFlags::EXCL | OFlags::CLOEXEC;
        let mut out = File::from(fs::openat(
            dir,
            tmp.as_str(),
            flags,
            Mode::from_raw_mode(0o666),
        )?);
        let written = out.write_all(bytes);
        let result = ready(written, close_file(out)).and_then(|()| {
            if cancelled() {
                return Err(std::io::Error::other("interrupted Inspector preparation"));
            }
            fs::renameat(dir, tmp.as_str(), dir, name).map_err(Into::into)
        });
        if let Err(error) = result {
            match fs::unlinkat(dir, tmp.as_str(), AtFlags::empty()) {
                Ok(()) | Err(Errno::NOENT) => {}
                Err(e) => return Err(format!("{name}: {error} (cleanup failed: {e})").into()),
            }
            return Err(format!("{name}: {error}").into());
        }
        Ok(())
    }

    // This checks the two signatures only. Reads and seeks are OS observations.
    fn image(path: &Path) -> Result<()> {
        use std::os::unix::fs::OpenOptionsExt;
        // A damaged package may contain a FIFO with no writer.
        let mut file = File::options()
            .read(true)
            .custom_flags(libc::O_NONBLOCK)
            .open(path)
            .map_err(|e| io_message(&e, path))?;
        let mut header = [0u8; 64];
        let mut signature = [0u8; 4];
        if file.read_exact(&mut header).is_ok()
            && pe_offset(&header).is_some_and(|offset| {
                file.seek(SeekFrom::Start(offset)).is_ok()
                    && file.read_exact(&mut signature).is_ok()
                    && pe_signature(&signature)
            })
        {
            return Ok(());
        }
        Err(format!(
            "Bad IL format. The format of the file '{}' is invalid.",
            path.display()
        )
        .into())
    }

    pub(crate) fn check_producer(path: &Path) -> Result<()> {
        let dll = path.canonicalize().map_err(|e| io_message(&e, path))?;
        let config = dll.with_extension("runtimeconfig.json");
        let policy = dll.with_file_name(format!(
            "{}hostpolicy.{}",
            std::env::consts::DLL_PREFIX,
            std::env::consts::DLL_EXTENSION
        ));
        let runtime: Value = if config.is_file() {
            let bytes = std::fs::read(&config).map_err(|e| io_message(&e, &config))?;
            serde_json::from_slice(&bytes)?
        } else {
            Value::Null
        };
        let options = &runtime["runtimeOptions"];
        if !producer_layout(
            options["framework"].is_object(),
            options["frameworks"].is_array(),
            policy.is_file(),
        ) {
            return Err(format!(
                "{} was not found and {} is unavailable",
                config.display(),
                policy.display()
            )
            .into());
        }
        let images = [
            dll.clone(),
            dll.with_file_name("StrataLint.Engine.dll"),
            dll.with_file_name("StrataLint.Engineering.dll"),
            dll.with_file_name("StrataLint.Runtime.dll"),
            dll.with_file_name("Trureturing.Truth.dll"),
        ];
        check_each(images.len(), |i| image(&images[i]))
    }

    pub(crate) fn publish(
        modules: BTreeMap<String, String>,
        configs: Vec<String>,
        input: UtilityInput,
        cancelled: impl Fn() -> bool,
    ) -> Result<()> {
        let root = File::open(".")?;
        let utilities = match input {
            UtilityInput::Workspace(mut snapshot) => {
                let Some(Value::Object(rows)) = snapshot.get_mut("utilities").map(Value::take)
                else {
                    return Err("invalid utility inventory".into());
                };
                validate(&root, &rows)?;
                rows
            }
            UtilityInput::Scoped(rows) => scoped_utilities(&root, &modules, rows)?,
        };
        catch_file_limit()?;
        let dir = state(root)?;
        write_changed(
            &dir,
            "report-format",
            b"stratalint-raw-lean-report-v4\n",
            &cancelled,
        )?;
        write_changed(
            &dir,
            "module-inputs.json",
            &table(modules, configs, &utilities)?,
            &cancelled,
        )
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn cancelled_table_replacement_preserves_the_prior_file_and_cleans_the_temporary() {
            let path = std::env::temp_dir().join(uuid::Uuid::new_v4().to_string());
            std::fs::create_dir(&path).unwrap();
            let root = File::open(&path).unwrap();
            let name = "module-inputs.json";
            std::fs::write(path.join(name), b"prior").unwrap();
            assert!(write_changed(&root, name, b"new", &|| true).is_err());
            assert_eq!(std::fs::read(path.join(name)).unwrap(), b"prior");
            assert_eq!(std::fs::read_dir(&path).unwrap().count(), 1);
            write_changed(&root, name, b"new", &|| false).unwrap();
            assert_eq!(std::fs::read(path.join(name)).unwrap(), b"new");
            std::fs::remove_dir_all(path).unwrap();
        }

        #[test]
        fn obligations_bind_unique_paths_and_current_claim_bytes() {
            let path = std::env::temp_dir().join(uuid::Uuid::new_v4().to_string());
            std::fs::create_dir(&path).unwrap();
            let root = File::open(&path).unwrap();
            let source = path.join("Claim.lean");
            std::fs::write(&source, "claim").unwrap();
            let hash = digest(File::open(&source).unwrap()).unwrap();
            let row = json!({
                "modulePath":"Check.lean","claimGid":"Claim.c","claimModule":"Claim",
                "claimSelector":"c","claimSourcePath":"Claim.lean","claimSourceSha256":format!("sha256:{hash}"),
                "resultGid":"Check.r","resultModule":"Check","resultSelector":"r"
            });
            let check = |rows: Value| validate(&root, rows.as_object().unwrap());
            let original = json!({"Check.lean":row});
            check(original.clone()).unwrap();
            assert!(check(json!({"Check.lean":row,"Other.lean":row})).is_err());
            for field in row.as_object().unwrap().keys() {
                for bad in [Value::Null, json!(""), json!(1)] {
                    let mut changed = original.clone();
                    changed["Check.lean"][field] = bad;
                    assert!(check(changed).is_err(), "{field}");
                }
            }
            let mut extra = original.clone();
            extra["Check.lean"]["unexpected"] = json!("x");
            assert!(check(extra).is_err());
            std::fs::write(&source, "changed").unwrap();
            assert_eq!(
                check(original.clone()).unwrap_err().to_string(),
                "stale authoritative claim source"
            );
            std::fs::write(&source, "claim").unwrap();
            check(original).unwrap();
            std::fs::remove_dir_all(&path).unwrap();
        }
    }
}
