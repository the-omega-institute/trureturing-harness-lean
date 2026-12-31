//! Assemble the two locked Report targets with their private reader data.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (regular && (mode & 0o111u32) != 0 && bytes.len() > 0 && declared.len() > 0
        && actual@ == expected@ && observed@ == declared@),
))]
fn target(
    regular: bool,
    mode: u32,
    bytes: &[u8],
    actual: &[u8],
    expected: &[u8],
    observed: &[u8],
    declared: &[u8],
) -> bool {
    super::executable(regular, mode)
        && !bytes.is_empty()
        && !declared.is_empty()
        && super::same_bytes(actual, expected)
        && super::same_bytes(observed, declared)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (regular && (expected_mode == 0o644u32 || expected_mode == 0o755u32)
        && mode == expected_mode && actual@ == expected@),
))]
fn matches_member(
    regular: bool,
    mode: u32,
    expected_mode: u32,
    actual: &[u8],
    expected: &[u8],
) -> bool {
    (expected_mode == 0o644 || expected_mode == 0o755)
        && super::member_header(regular, true, mode, expected_mode == 0o755)
        && super::same_bytes(actual, expected)
}

#[cfg(not(verus_keep_ghost))]
pub(super) use distribution::assemble;

#[cfg(not(verus_keep_ghost))]
mod distribution {
    use crate::native::{write_blob, Result, FILES, RUNTIME, WORKER};
    use crate::report_inputs::{report_inputs, FROZEN_INPUTS, RECOVERY};
    use serde_json::{json, Value};
    use sha2::{Digest, Sha256};
    use std::{collections::BTreeMap, fs, io::Read, os::unix::fs::PermissionsExt, path::Path};

    const COMPANION: &str = "trureturing-report-companion";
    const PUBLICATION: &str = "trureturing-compiler-publication";
    const SOURCES: &str = include_str!("../report-sources.txt");
    const READERS: &str = include_str!("../report-readers.txt");

    type Members = BTreeMap<String, (Vec<u8>, u32)>;

    fn digest(bytes: &[u8]) -> String {
        format!("{:x}", Sha256::digest(bytes))
    }

    fn regular(path: &Path) -> Result<(Vec<u8>, fs::Metadata)> {
        use std::os::unix::fs::OpenOptionsExt;
        let mut file = fs::OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NONBLOCK | libc::O_NOFOLLOW)
            .open(path)?;
        let meta = file.metadata()?;
        if !meta.is_file() {
            return Err(format!("expected a regular file at {}", path.display()).into());
        }
        let mut bytes = Vec::new();
        file.read_to_end(&mut bytes)?;
        Ok((bytes, meta))
    }

    // Cargo escapes spaces in Make paths. Handle that escape only, without
    // interpreting the contents as a shell command or dropping backslashes.
    fn paths(row: &str) -> Vec<String> {
        let mut result = Vec::new();
        let mut word = String::new();
        let mut chars = row.chars().peekable();
        while let Some(ch) = chars.next() {
            if ch == '\\' && chars.peek() == Some(&' ') {
                word.push(' ');
                chars.next();
            } else if ch.is_ascii_whitespace() {
                if !word.is_empty() {
                    result.push(std::mem::take(&mut word));
                }
            } else {
                word.push(ch);
            }
        }
        if !word.is_empty() {
            result.push(word);
        }
        result
    }

    // Cargo emits a single target line for each release executable. Resolve
    // ../ shared modules against the checkout, then drop runner-specific roots.
    fn inputs(root: &Path, executable: &Path) -> Result<String> {
        let info = String::from_utf8(regular(&executable.with_extension("d"))?.0)?;
        let (output, dependencies) = info
            .trim_end()
            .split_once(": ")
            .ok_or("missing Cargo target")?;
        let output = output.replace("\\ ", " ");
        if Path::new(&output).canonicalize()? != executable || dependencies.contains('\n') {
            return Err("wrong Cargo target".into());
        }
        let mut names = Vec::new();
        for path in paths(dependencies) {
            let path = Path::new(&path).canonicalize()?;
            let relative = path
                .strip_prefix(root)?
                .to_str()
                .ok_or("non-UTF8 build input")?;
            names.push(relative.to_owned());
        }
        names.sort_unstable();
        Ok(names.join("\n"))
    }

    fn build(
        root: &Path,
        release: &Path,
        program: &str,
        project: &str,
    ) -> Result<(Vec<u8>, Value)> {
        let path = release.join(program);
        let (bytes, meta) = regular(&path)?;
        let hash = digest(&bytes);
        let pinned = String::from_utf8(regular(&path.with_extension("sha256"))?.0)?;
        let observed = inputs(root, &path)?;
        let declared = SOURCES
            .lines()
            .filter_map(|line| {
                let (name, file) = line.split_once(' ')?;
                (name == program).then_some(file)
            })
            .collect::<Vec<_>>()
            .join("\n");
        if !super::target(
            meta.is_file(),
            meta.permissions().mode(),
            &bytes,
            hash.as_bytes(),
            pinned.trim_end().as_bytes(),
            observed.as_bytes(),
            declared.as_bytes(),
        ) {
            return Err(format!("unexpected {program} bytes, mode or build inputs").into());
        }
        let lock = digest(&regular(&root.join(project).join("Cargo.lock"))?.0);
        let manifest = digest(&regular(&root.join(project).join("Cargo.toml"))?.0);
        Ok((
            bytes,
            json!({"target": program, "sha256":hash, "lock_sha256":lock,
            "manifest_sha256":manifest, "inputs":observed.lines().collect::<Vec<_>>() }),
        ))
    }

    fn issued(platform: &str) -> Result<&'static str> {
        match (platform, std::env::consts::OS, std::env::consts::ARCH) {
            ("linux-x86_64", "linux", "x86_64") => {
                Ok("eab6fd85d35e24a061450107b7f94675abb31cf7addd5da909fadf7aa56ac96a")
            }
            ("linux-aarch64", "linux", "aarch64") => {
                Ok("bbbc149f39840ec6b75ceeaaddaf8dc24a30452bf63ab7365c0377b2a1013ca3")
            }
            ("macos-aarch64", "macos", "aarch64") => {
                Ok("1944c47a2a958f5c7d59d7390c969e1e15bfaf2ed8c7e2eaf9ed01189ddd6672")
            }
            _ => Err("Report issuer does not match this build platform".into()),
        }
    }

    fn verify(archive: &Path, mut expected: Members) -> Result<()> {
        let reader = flate2::read::GzDecoder::new(fs::File::open(archive)?);
        let mut tar = tar::Archive::new(reader);
        for item in tar.entries()? {
            let mut item = item?;
            let name = item.path_bytes();
            let name = std::str::from_utf8(&name)?;
            let (bytes, mode) = expected
                .remove(name)
                .ok_or_else(|| format!("unexpected or duplicate Report member {name}"))?;
            let mut actual = Vec::new();
            item.read_to_end(&mut actual)?;
            if !super::matches_member(
                item.header().entry_type().is_file(),
                item.header().mode()?,
                mode,
                &actual,
                &bytes,
            ) {
                return Err("changed Report member type, mode or contents".into());
            }
        }
        if let Some(name) = expected.keys().next() {
            return Err(format!("missing Report member {name}").into());
        }
        // Read through the gzip trailer even after tar's end marker.
        std::io::copy(&mut tar.into_inner(), &mut std::io::sink())?;
        Ok(())
    }

    pub(crate) fn assemble(
        issued_dir: &Path,
        release: &Path,
        output: &Path,
        platform: &str,
    ) -> Result<()> {
        let pin = issued(platform)?;
        if output.symlink_metadata().is_ok() {
            return Err(format!("output already exists: {}", output.display()).into());
        }
        let root = std::env::current_dir()?.canonicalize()?;
        let tree = std::env::var("PACKAGE_TREE")?;
        if tree.len() != 40 || !tree.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err("invalid Report source tree".into());
        }
        let release = release.canonicalize()?;
        let (worker, worker_info) = build(&root, &release, WORKER, "tools/compiled-judge-runtime")?;
        let (companion, companion_info) = build(&root, &release, COMPANION, "compiler-cache")?;
        let mut source = crate::issued_inputs::original(&issued_dir.join("858.tar.gz"), pin)?;
        if !source
            .get("recovery-sources.txt")
            .is_some_and(|(v, _)| v == RECOVERY.as_bytes())
        {
            return Err("unexpected recovery source manifest".into());
        }
        let manifest = report_inputs(FILES).manifest;
        let mut expected = Members::new();
        for name in manifest
            .lines()
            .chain(FROZEN_INPUTS.lines())
            .chain(RECOVERY.lines())
            .chain(READERS.lines())
            .chain(["LICENSE", "recovery-sources.txt"])
        {
            let value = source
                .remove(name)
                .ok_or_else(|| format!("missing or repeated Report input {name}"))?;
            expected.insert(name.to_owned(), value);
        }
        let provenance = json!({
            "source_tree":tree, "platform":platform, "issued_sha256":pin,
            "runtime_files_sha256":digest(manifest.as_bytes()),
            "programs":{(RUNTIME):worker_info,(PUBLICATION):companion_info}
        });
        for (name, bytes, mode) in [
            (RUNTIME, worker, 0o755),
            (PUBLICATION, companion, 0o755),
            ("runtime-files.txt", manifest.into_bytes(), 0o644),
            (
                "provenance.json",
                serde_json::to_vec_pretty(&provenance)?,
                0o644,
            ),
        ] {
            if expected.insert(name.into(), (bytes, mode)).is_some() {
                return Err(format!("conflicting Report input {name}").into());
            }
        }
        let stage = tempfile::Builder::new()
            .prefix(".report-")
            .tempdir_in(output.parent().ok_or("missing output parent")?)?;
        let payload = stage.path().join("payload");
        let archive = stage.path().join("runtime.tar.gz");
        for (name, (bytes, mode)) in &expected {
            write_blob(&payload.join(name), bytes, *mode)?;
        }
        crate::worker_package_archive::package(&payload, &archive)?;
        verify(&archive, expected)?;
        fs::hard_link(archive, output)?;
        Ok(())
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::io::Write;

        #[test]
        fn both_components_need_executable_bytes_and_complete_build_inputs() {
            let valid = |regular, mode, bytes: &[u8], hash: &[u8], paths: &[u8]| {
                super::super::target(regular, mode, bytes, hash, b"hash", paths, b"one\ntwo")
            };
            assert!(valid(true, 0o755, b"program", b"hash", b"one\ntwo"));
            assert!(!valid(false, 0o755, b"program", b"hash", b"one\ntwo"));
            assert!(!valid(true, 0o644, b"program", b"hash", b"one\ntwo"));
            assert!(!valid(true, 0o755, b"", b"hash", b"one\ntwo"));
            assert!(!valid(true, 0o755, b"program", b"bad", b"one\ntwo"));
            assert!(!valid(true, 0o755, b"program", b"hash", b"one"));
            assert!(!valid(true, 0o755, b"program", b"hash", b"one\ntwo\nthree"));
        }

        #[test]
        fn reject_build_pipes_without_waiting_for_a_writer() -> Result<()> {
            let temp = tempfile::tempdir()?;
            let release = temp.path().canonicalize()?;
            let program = release.join(WORKER);
            fs::write(&program, b"worker")?;
            fs::set_permissions(&program, fs::Permissions::from_mode(0o755))?;
            for ext in ["sha256", "d"] {
                let sidecar = program.with_extension(ext);
                let fifo = std::ffi::CString::new(sidecar.as_os_str().as_encoded_bytes())?;
                // SAFETY: NUL-terminated name under this private fixture.
                assert_eq!(unsafe { libc::mkfifo(fifo.as_ptr(), 0o600) }, 0);
                let error = build(&release, &release, WORKER, "project")
                    .unwrap_err()
                    .to_string();
                assert!(
                    error.contains("expected a regular file")
                        && error.contains(sidecar.to_str().unwrap()),
                    "{error}"
                );
                fs::remove_file(&sidecar)?;
                fs::write(sidecar, digest(b"worker"))?;
            }
            Ok(())
        }

        #[test]
        fn cargo_inputs_are_bound_to_one_output_and_checkout() -> Result<()> {
            let temp = tempfile::tempdir()?;
            let dir = temp.path().canonicalize()?;
            let root = dir.join("checkout with spaces");
            fs::create_dir_all(root.join("src"))?;
            let binary = dir.join("release binary");
            fs::write(&binary, "binary")?;
            fs::write(root.join("one"), "one")?;
            fs::write(root.join("two"), "two")?;
            let info = binary.with_extension("d");
            let row = format!(
                "{}: {}/two {}/src/../one\n",
                binary.display(),
                root.display(),
                root.display()
            );
            let row = row
                .replace("checkout with spaces", r"checkout\ with\ spaces")
                .replace("release binary", r"release\ binary");
            fs::write(&info, &row)?;
            assert_eq!(inputs(&root, &binary)?, "one\ntwo");
            fs::write(&info, row.repeat(2))?;
            assert!(inputs(&root, &binary).is_err());
            fs::write(
                &info,
                format!("{}: {}\n", binary.display(), binary.display()),
            )?;
            assert!(inputs(&root, &binary).is_err());
            fs::write(
                &info,
                format!(
                    "{}: {}\n",
                    root.join("one").display(),
                    root.join("two").display()
                ),
            )?;
            assert!(inputs(&root, &binary).is_err());
            Ok(())
        }

        #[test]
        fn readback_requires_each_expected_member_once_and_a_valid_trailer() -> Result<()> {
            let temp = tempfile::tempdir()?;
            let archive = temp.path().join("candidate");
            let members = Members::from([
                (RUNTIME.into(), (b"worker".to_vec(), 0o755)),
                (PUBLICATION.into(), (b"companion".to_vec(), 0o755)),
                ("reader".into(), (b"data".to_vec(), 0o644)),
            ]);
            let write = |items: &[&str]| -> Result<()> {
                let gzip = flate2::write::GzEncoder::new(
                    fs::File::create(&archive)?,
                    flate2::Compression::fast(),
                );
                let mut tar = tar::Builder::new(gzip);
                for &name in items {
                    let (bytes, mode) = &members[name];
                    let mut header = tar::Header::new_gnu();
                    header.set_size(bytes.len() as u64);
                    header.set_mode(*mode);
                    header.set_cksum();
                    tar.append_data(&mut header, name, &bytes[..])?;
                }
                tar.into_inner()?.finish()?.flush()?;
                Ok(())
            };
            write(&[RUNTIME, "reader"])?;
            assert!(verify(&archive, members.clone()).is_err());
            write(&[RUNTIME, PUBLICATION, "reader", "reader"])?;
            assert!(verify(&archive, members.clone()).is_err());
            write(&[RUNTIME, PUBLICATION, "reader"])?;
            for (name, change) in [(RUNTIME, true), (PUBLICATION, true), ("reader", false)] {
                let mut other = members.clone();
                let (bytes, mode) = other.get_mut(name).unwrap();
                if change {
                    bytes[0] ^= 1;
                } else {
                    *mode = 0o755;
                }
                assert!(verify(&archive, other).is_err());
            }
            let len = archive.metadata()?.len();
            fs::OpenOptions::new()
                .write(true)
                .open(&archive)?
                .set_len(len - 1)?;
            assert!(verify(&archive, members.clone()).is_err());
            write(&[RUNTIME, PUBLICATION, "reader"])?;
            verify(&archive, members)
        }
    }
}
