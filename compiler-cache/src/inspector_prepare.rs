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

// Only a paired worker selects a managed producer. Validate its declared
// inputs as data, without loading the assemblies or searching the checkout.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (absolute && regular),
))]
fn producer_path(absolute: bool, regular: bool) -> bool {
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
    requires forall|j:usize| j < 5 ==> #[trigger] check.requires((j,)),
    ensures match result {
        Ok(()) => forall|j:usize| j < 5 ==> #[trigger] checked(check, j),
        Err(e) => exists|i:usize| i < 5 && #[trigger] check.ensures((i,),Err::<(),E>(e))
            && forall|j:usize| j < i ==> #[trigger] checked(check, j),
    },
))]
fn check_images<E, F: Fn(usize) -> Result<(), E>>(check: F) -> Result<(), E> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= 5,
            forall|j:usize| j < 5 ==> #[trigger] check.requires((j,)),
            forall|j:usize| j < i ==> #[trigger] checked(check, j),
        decreases 5 - i,
    ))]
    while i < 5 {
        let result = check(i);
        if let Err(e) = result {
            return Err(e);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(result is Ok);
            assert(checked(check, i));
        }
        i += 1;
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::{
        inspector_child::{optional, phase_with},
        inspector_rows::canonical_bytes,
        observer_io::{catch_file_limit, close_file, ready},
        publication_policy::equal_bytes,
        report_command::runtime::operand,
        report_glob::matches_glob,
        report_selection::runtime::{Inputs, directory, inspector_inputs},
        report_shard_verify::runtime::io_message,
        source_graph::runtime::digest,
        utility_workspace::runtime::workspace,
    };
    use rustix::{
        fs::{self, AtFlags, Mode, OFlags},
        io::Errno,
    };
    use serde_json::{Map, Value, json};
    use std::{
        ffi::OsString,
        fs::File,
        io::{Read, Seek, SeekFrom, Write},
        path::Path,
        process::ExitCode,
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

    fn validate(root: &File, utilities: &Map<String, Value>) -> Result<()> {
        // The workspace is keyed by unique source path. Checking modulePath
        // against that key also rules out duplicate obligations.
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
        for (key, row) in utilities {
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
        }
        Ok(())
    }

    fn table(inputs: Inputs, utilities: &Map<String, Value>) -> Result<Vec<u8>> {
        let mut records = Map::new();
        for (name, path) in &inputs.modules {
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
        let modules: Vec<_> = inputs.modules.into_keys().collect();
        canonical_bytes(
            &mut json!({"modules":modules,"configs":inputs.configs,"records":records}),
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

    fn write_changed(dir: &File, name: &str, bytes: &[u8]) -> Result<()> {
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
        let result = ready(written, close_file(out))
            .and_then(|()| fs::renameat(dir, tmp.as_str(), dir, name).map_err(Into::into));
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

    fn check_producer(path: &Path) -> Result<()> {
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
        check_images(|i| image(&images[i]))
    }

    fn prepare(args: &[OsString], log: Option<&Path>) -> Result<()> {
        let root = Path::new(operand(args, "prepare", "root")?);
        std::env::set_current_dir(root).map_err(|e| io_message(&e, root))?;
        let inputs = phase_with(log, "native-input-selection", "", inspector_inputs)?;
        let producer = optional("STRATALINT_LEAN_PRODUCER_DLL");
        if let Some(path) = &producer {
            if !producer_path(path.is_absolute(), path.is_file()) {
                return Err("candidate Lean producer must be an existing absolute path".into());
            }
        }
        let snapshot = phase_with(log, "native-utility-input", "", || {
            if let Some(path) = producer {
                check_producer(&path)?;
            }
            workspace(&[])
        })?;
        phase_with(log, "native-input-files", "", || {
            let utilities = snapshot["utilities"]
                .as_object()
                .ok_or("invalid utility inventory")?;
            let root = File::open(".")?;
            validate(&root, utilities)?;
            catch_file_limit()?;
            let dir = state(root)?;
            write_changed(&dir, "report-format", b"stratalint-raw-lean-report-v4\n")?;
            write_changed(&dir, "module-inputs.json", &table(inputs, utilities)?)
        })
    }

    pub(crate) fn run(args: &[OsString]) -> ExitCode {
        // Keep the caller's log location even after entering the workspace.
        let path =
            optional("STRATALINT_INSPECTOR_PHASES").map(|p| std::path::absolute(&p).unwrap_or(p));
        let log = path.as_deref();
        match phase_with(log, "native-prepare", "", || {
            phase_with(log, "native-inputs", "", || prepare(args, log))
        }) {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("lean-inspector-native: {e}");
                ExitCode::FAILURE
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;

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
