//! Bind the installed Report programs to their issued roles and digests.
use crate::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid == (worker@ == "trureturing-report-worker".spec_bytes()
        && companion@ == "trureturing-report-companion".spec_bytes())
))]
pub(crate) fn dedicated_targets(worker: &[u8], companion: &[u8]) -> bool {
    equal_bytes(worker, "trureturing-report-worker".as_bytes())
        && equal_bytes(companion, "trureturing-report-companion".as_bytes())
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid == (worker@ != companion@ && worker@ == installed_worker@
        && companion@ == installed_companion@)
))]
pub(crate) fn matches_pair(
    worker: &[u8],
    companion: &[u8],
    installed_worker: &[u8],
    installed_companion: &[u8],
) -> bool {
    !equal_bytes(worker, companion)
        && equal_bytes(worker, installed_worker)
        && equal_bytes(companion, installed_companion)
}

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub(crate) enum Installation {
    Dedicated,
    LegacyPair,
    LegacySingle,
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> part.len() > 0 && part@ != ".".spec_bytes() && part@ != "..".spec_bytes()
        && (forall|i: int| 0 <= i < part.len() ==>
            #[trigger] part@[i] != 0 && part@[i] != 10 && part@[i] != 13)
))]
fn input_component(part: &[u8]) -> bool {
    if part.is_empty() || equal_bytes(part, ".".as_bytes()) || equal_bytes(part, "..".as_bytes()) {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= part.len(),
            forall|j: int| 0 <= j < i ==>
                #[trigger] part@[j] != 0 && part@[j] != 10 && part@[j] != 13,
        decreases part.len() - i,
    ))]
    while i < part.len() {
        if matches!(part[i], 0 | 10 | 13) {
            return false;
        }
        i += 1;
    }
    true
}

// The JSON reader observes typed fields. Counting the unique keys excludes
// unknown fields even when the required subset is present.
struct Fields<'a> {
    count: usize,
    programs: bool,
    worker_object: bool,
    companion_object: bool,
    revision: &'a [u8],
    source: &'a [u8],
    sdk: &'a [u8],
    project: &'a [u8],
    build_launcher: bool,
    cache_regeneration: bool,
    report_reader: bool,
    inspector: bool,
    native_sha256: bool,
    shard_reader: bool,
    yaml_dotnet: bool,
    facet_reader: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn dedicated(f: &Fields) -> bool {
        f.programs && f.worker_object && f.companion_object && !f.native_sha256 && f.count == 5
    }

    spec fn historical(f: &Fields) -> bool {
        !f.programs && f.revision@ == "46ede580147cee8cf0cf0f717e274ee7b7e017a7".spec_bytes()
        && f.source.len() > 0 && f.sdk.len() > 0 && f.project.len() > 0
        && f.build_launcher && f.cache_regeneration && f.report_reader
    }

    spec fn paired(f: &Fields) -> bool {
        historical(f) && f.inspector && f.native_sha256 && f.shard_reader
        && (f.count == 10 && !f.yaml_dotnet && !f.facet_reader
            || f.count == 11 && f.yaml_dotnet && !f.facet_reader
            || f.count == 12 && f.yaml_dotnet && f.facet_reader)
    }

    spec fn single(f: &Fields) -> bool {
        historical(f) && f.count == 7 && !f.inspector && !f.native_sha256
        && !f.shard_reader && !f.yaml_dotnet && !f.facet_reader
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Some(Installation::Dedicated)) == dedicated(f),
    (result == Some(Installation::LegacyPair)) == paired(f),
    (result == Some(Installation::LegacySingle)) == single(f),
    (result == None::<Installation>) == !(dedicated(f) || paired(f) || single(f))
))]
fn classify(f: &Fields) -> Option<Installation> {
    if f.programs {
        return if f.count == 5 && !f.native_sha256 && f.worker_object && f.companion_object {
            Some(Installation::Dedicated)
        } else {
            None
        };
    }
    if !equal_bytes(
        f.revision,
        "46ede580147cee8cf0cf0f717e274ee7b7e017a7".as_bytes(),
    ) || f.source.is_empty()
        || f.sdk.is_empty()
        || f.project.is_empty()
        || !f.build_launcher
        || !f.cache_regeneration
        || !f.report_reader
    {
        return None;
    }
    if f.count == 7
        && !f.native_sha256
        && !f.inspector
        && !f.shard_reader
        && !f.yaml_dotnet
        && !f.facet_reader
    {
        return Some(Installation::LegacySingle);
    }
    if f.inspector
        && f.native_sha256
        && f.shard_reader
        && match (f.yaml_dotnet, f.facet_reader) {
            (false, false) => f.count == 10,
            (true, false) => f.count == 11,
            (true, true) => f.count == 12,
            (false, true) => false,
        }
    {
        return Some(Installation::LegacyPair);
    }
    None
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::observe;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::Installation;
    use crate::{publication_policy, unique_json};
    use rustix::{
        fs::{open, openat, statat, AtFlags, Mode, OFlags},
        io::Errno,
    };
    use serde::Deserialize;
    use serde_json::Value;
    use sha2::{Digest, Sha256};
    use std::{
        fs::File,
        io::{self, Read},
        os::unix::fs::{MetadataExt, PermissionsExt},
        path::{Component, Path},
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    const WORKER: &str = "trureturing-compiled-judge-runtime";
    const COMPANION: &str = "trureturing-compiler-publication";
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Pair<T> {
        #[serde(rename = "trureturing-compiled-judge-runtime")]
        worker: T,
        #[serde(rename = "trureturing-compiler-publication")]
        companion: T,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Dedicated {
        source_tree: String,
        platform: String,
        issued_sha256: String,
        runtime_files_sha256: String,
        programs: Pair<Program>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Program {
        target: String,
        sha256: String,
        lock_sha256: String,
        manifest_sha256: String,
        inputs: Vec<String>,
    }

    impl Program {
        fn valid_inputs(&self) -> bool {
            publication_policy::report_digest(self.lock_sha256.as_bytes())
                && publication_policy::report_digest(self.manifest_sha256.as_bytes())
                && !self.inputs.is_empty()
                && self.inputs.windows(2).all(|pair| pair[0] < pair[1])
                && self.inputs.iter().all(|name| {
                    name.split('/')
                        .all(|part| super::input_component(part.as_bytes()))
                })
        }
    }

    fn directory(path: &Path) -> Result<File> {
        let (Some(package), true) = (path.parent(), path.is_absolute()) else {
            return Err("Report worker path must be absolute".into());
        };
        if path
            .as_os_str()
            .as_encoded_bytes()
            .rsplit(|&b| b == b'/')
            .next()
            != Some(WORKER.as_bytes())
        {
            return Err("unexpected Report worker filename".into());
        }
        let flags = OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC;
        // Resolve ancestors such as macOS /var and /tmp. The installed package
        // directory itself remains the final no-follow component.
        let parent = package
            .parent()
            .ok_or("missing Report worker package parent")?
            .canonicalize()?;
        let mut dir = File::from(open("/", flags, Mode::empty())?);
        for part in parent.components().skip(1) {
            let Component::Normal(name) = part else {
                return Err("invalid Report worker package path".into());
            };
            dir = File::from(openat(&dir, name, flags, Mode::empty())?);
        }
        let package_name = package
            .file_name()
            .ok_or("missing Report worker package directory")?;
        dir = File::from(openat(&dir, package_name, flags, Mode::empty())?);
        Ok(dir)
    }

    fn member(dir: &File, name: &str, executable: bool) -> Result<File> {
        let flags = OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC;
        let file = File::from(openat(dir, name, flags, Mode::empty())?);
        let metadata = file.metadata()?;
        if !metadata.is_file()
            || metadata.nlink() != 1
            || metadata.len() == 0
            || (executable && metadata.permissions().mode() & 0o111 == 0)
        {
            return Err(format!("invalid Report worker package member {name}").into());
        }
        Ok(file)
    }

    fn digest(mut file: File) -> Result<String> {
        let mut hash = Sha256::new();
        io::copy(&mut file, &mut hash)?;
        Ok(format!("{:x}", hash.finalize()))
    }

    fn verify_pair(dir: &File, worker: &str, companion: &str) -> Result<()> {
        if !super::matches_pair(
            worker.as_bytes(),
            companion.as_bytes(),
            digest(member(dir, WORKER, true)?)?.as_bytes(),
            digest(member(dir, COMPANION, true)?)?.as_bytes(),
        ) {
            return Err("Report worker program digests differ from package provenance".into());
        }
        Ok(())
    }

    fn dedicated(dir: &File, record: Dedicated) -> Result<()> {
        let platform = match (std::env::consts::OS, std::env::consts::ARCH) {
            ("linux", "x86_64") => "linux-x86_64",
            ("linux", "aarch64") => "linux-aarch64",
            ("macos", "aarch64") => "macos-aarch64",
            _ => return Err("unsupported Report worker platform".into()),
        };
        if record.platform != platform
            || !publication_policy::commit_id(record.source_tree.as_bytes())
            || !publication_policy::report_digest(record.issued_sha256.as_bytes())
            || !super::dedicated_targets(
                record.programs.worker.target.as_bytes(),
                record.programs.companion.target.as_bytes(),
            )
            || !record.programs.worker.valid_inputs()
            || !record.programs.companion.valid_inputs()
        {
            return Err("invalid dedicated Report worker provenance".into());
        }
        verify_pair(
            dir,
            &record.programs.worker.sha256,
            &record.programs.companion.sha256,
        )?;
        if digest(member(dir, "runtime-files.txt", false)?)? != record.runtime_files_sha256 {
            return Err("Report worker runtime manifest differs from package provenance".into());
        }
        Ok(())
    }

    fn legacy_single(dir: &File) -> Result<()> {
        match statat(dir, COMPANION, AtFlags::SYMLINK_NOFOLLOW) {
            Ok(_) => {
                return Err("unexpected companion in single-program Report worker package".into())
            }
            Err(Errno::NOENT) => (),
            Err(error) => return Err(error.into()),
        }
        let actual = digest(member(dir, WORKER, true)?)?;
        if !crate::LEGACY_LAUNCHERS.contains(&actual.as_str()) {
            return Err("unrecognized historical Report worker launcher".into());
        }
        Ok(())
    }

    pub(crate) fn observe(path: &Path) -> Result<Installation> {
        let dir = directory(path)?;
        let mut bytes = Vec::new();
        member(&dir, "provenance.json", false)?.read_to_end(&mut bytes)?;
        let record = unique_json::decode(&bytes)?;
        let provenance = record
            .as_object()
            .ok_or("expected Report worker provenance object")?;
        let text = |name: &str| {
            provenance
                .get(name)
                .and_then(Value::as_str)
                .unwrap_or_default()
                .as_bytes()
        };
        let object = |name: &str| provenance.get(name).is_some_and(Value::is_object);
        // Serde also decodes structs from positional arrays. The issuer writes named records.
        let programs = record.get("programs").and_then(Value::as_object);
        let program = |name: &str| {
            programs
                .and_then(|p| p.get(name))
                .is_some_and(Value::is_object)
        };
        let installation = super::classify(&super::Fields {
            count: provenance.len(),
            programs: programs.is_some(),
            worker_object: program(WORKER),
            companion_object: program(COMPANION),
            revision: text("revision"),
            source: text("source"),
            sdk: text("dotnet_sdk"),
            project: text("managed_project"),
            build_launcher: object("build_launcher"),
            cache_regeneration: object("cache_regeneration"),
            report_reader: object("report_reader"),
            inspector: object("inspector"),
            native_sha256: object("native_sha256"),
            shard_reader: object("shard_reader"),
            yaml_dotnet: object("yaml_dotnet"),
            facet_reader: object("facet_reader"),
        })
        .ok_or("unsupported Report worker provenance schema")?;
        match installation {
            Installation::Dedicated => dedicated(&dir, serde_json::from_value(record)?)?,
            Installation::LegacyPair => {
                let pair: Pair<&str> = Pair::deserialize(&provenance["native_sha256"])?;
                verify_pair(&dir, pair.worker, pair.companion)?;
            }
            Installation::LegacySingle => legacy_single(&dir)?,
        }
        Ok(installation)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;
        use std::{fs, os::unix::fs::symlink};

        const PROVENANCE: &str = "provenance.json";

        fn write(path: &Path, bytes: &[u8], mode: u32) -> Result<String> {
            fs::write(path, bytes)?;
            fs::set_permissions(path, fs::Permissions::from_mode(mode))?;
            Ok(format!("{:x}", Sha256::digest(bytes)))
        }

        fn pair(dir: &Path) -> Result<(String, String)> {
            Ok((
                write(&dir.join(WORKER), b"worker fixture", 0o755)?,
                write(&dir.join(COMPANION), b"companion fixture", 0o755)?,
            ))
        }

        fn legacy_base() -> Value {
            json!({
                "source": "fixture", "revision": "46ede580147cee8cf0cf0f717e274ee7b7e017a7",
                "managed_project": "fixture", "dotnet_sdk": "fixture",
                "report_reader": {}, "build_launcher": {}, "cache_regeneration": {},
            })
        }

        fn legacy_pair(dir: &Path) -> Result<Value> {
            let (worker, companion) = pair(dir)?;
            let mut record = legacy_base();
            record["inspector"] = json!({});
            record["shard_reader"] = json!({});
            record["native_sha256"] = json!({(WORKER): worker, (COMPANION): companion});
            Ok(record)
        }

        fn provenance(dir: &Path, record: &Value) -> Result<()> {
            fs::write(dir.join(PROVENANCE), serde_json::to_vec(record)?)?;
            Ok(())
        }

        #[test]
        fn follows_ancestor_aliases_but_rejects_package_and_member_links() -> Result<()> {
            let temp = tempfile::tempdir()?;
            let parent = temp.path().join("parent");
            let package = parent.join("package");
            fs::create_dir_all(&package)?;
            provenance(&package, &legacy_pair(&package)?)?;
            let alias = temp.path().join("alias");
            symlink(&parent, &alias)?;
            assert_eq!(
                observe(&alias.join("package").join(WORKER))?,
                Installation::LegacyPair
            );

            let linked_package = temp.path().join("linked-package");
            symlink(&package, &linked_package)?;
            assert!(observe(&linked_package.join(WORKER)).is_err());
            for name in [WORKER, COMPANION, PROVENANCE] {
                let member = package.join(name);
                let renamed = member.with_extension("unlinked");
                fs::rename(&member, &renamed)?;
                symlink(&renamed, &member)?;
                assert!(observe(&package.join(WORKER)).is_err());
                fs::remove_file(&member)?;
                fs::rename(renamed, member)?;
            }
            Ok(())
        }

        #[test]
        fn historical_single_rejects_unknown_launchers_and_dangling_companions() -> Result<()> {
            let temp = tempfile::tempdir()?;
            let dir = temp.path();
            provenance(dir, &legacy_base())?;
            let worker = dir.join(WORKER);
            write(&worker, b"unrecognized worker", 0o755)?;
            assert_eq!(
                observe(&worker).unwrap_err().to_string(),
                "unrecognized historical Report worker launcher"
            );
            symlink("missing", dir.join(COMPANION))?;
            assert_eq!(
                observe(&worker).unwrap_err().to_string(),
                "unexpected companion in single-program Report worker package"
            );
            Ok(())
        }
    }
}
