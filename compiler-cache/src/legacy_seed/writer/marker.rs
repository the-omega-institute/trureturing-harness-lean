//! Resume marker publication after the existing installer has committed products.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

enum Head {
    DecodeError,
    CommandError,
    Current,
}

// check_output(text=True) decodes stdout before inspecting the exit status.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is DecodeError) == !decoded,
    (result is CommandError) == (decoded && !success),
    (result is Current) == (decoded && success),
))]
fn observed_head(decoded: bool, success: bool) -> Head {
    if !decoded {
        Head::DecodeError
    } else if !success {
        Head::CommandError
    } else {
        Head::Current
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(replace => ensures
    replace == (written && closed),
))]
fn may_replace(written: bool, closed: bool) -> bool {
    written && closed
}

#[cfg(test)]
pub(crate) use runtime::publish;

#[cfg(test)]
mod runtime {
    use super::{Head, may_replace, observed_head};
    use crate::actions_identity::runtime::{
        command_error, decode_text, environment_value, file_error, stream_error,
    };
    use crate::actions_stage::continuation::runtime::Change;
    use crate::observer_io::wire_json;
    use serde_json::Value;
    use std::ffi::OsString;
    use std::fs::{self, File};
    use std::io::{self, Write};
    use std::os::fd::IntoRawFd;
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::fs::OpenOptionsExt;
    use std::path::{Path, PathBuf};
    use std::process::{Command, Output};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const CONTEXT: &str =
        "\n\nDuring handling of the above exception, another exception occurred:\n\n";

    fn refresh(
        root: &Path,
        log: &mut Vec<u8>,
        git: impl FnOnce(&Command) -> io::Result<Output>,
    ) -> Result<String> {
        let mut command = Command::new("git");
        command
            .current_dir(root)
            .args(["rev-parse", "--verify", "HEAD"]);
        let output = git(&command).map_err(|e| file_error(command.get_program(), e))?;
        log.extend_from_slice(&output.stderr);
        let text = decode_text(output.stdout);
        match observed_head(text.is_ok(), output.status.success()) {
            Head::DecodeError => text,
            Head::CommandError => Err(command_error(&command, output.status, &[]).into()),
            Head::Current => Ok(text?
                .trim_matches(|c: char| c.is_whitespace() || matches!(c, '\u{1c}'..='\u{1f}'))
                .to_owned()),
        }
    }

    // Use the freshly constructed binding, never the index object's key order.
    // The original uses json.dump defaults (spaces, ASCII escapes and one LF).
    fn record(
        binding: &Value,
        commit: &str,
        mut get: impl FnMut(&str) -> Option<OsString>,
    ) -> Result<String> {
        let reference = get("GITHUB_REF").unwrap_or_default();
        let run = get("GITHUB_RUN_ID").ok_or("KeyError: 'GITHUB_RUN_ID'")?;
        let attempt = get("GITHUB_RUN_ATTEMPT").ok_or("KeyError: 'GITHUB_RUN_ATTEMPT'")?;
        let mut fields = Vec::new();
        for key in [
            "schema",
            "mathlib",
            "os",
            "arch",
            "config",
            "execution",
            "producer_resume",
            "source_commit",
        ] {
            fields.push(format!("\"{key}\": {}", wire_json(&binding[key])?));
        }
        if let Some(check) = binding.get("verification") {
            fields.push(format!(
                r#""verification": {{"scenario": {}, "run": {}}}"#,
                wire_json(&check["scenario"])?,
                wire_json(&check["run"])?
            ));
        }
        let owner = format!(
            r#"{{"commit": {}, "ref": {}, "run": {}, "attempt": {}}}"#,
            wire_json(&Value::String(commit.to_owned()))?,
            environment_value(reference.as_bytes())?,
            environment_value(run.as_bytes())?,
            environment_value(attempt.as_bytes())?
        );
        Ok(format!(
            "{{\"binding\": {{{}}}, \"owner\": {owner}}}\n",
            fields.join(", ")
        ))
    }

    fn change(op: Change<'_>) -> Result<()> {
        Ok(op.apply().map_err(|e| e.0.join(CONTEXT))?)
    }

    fn temporary(parent: &Path, mut next: impl FnMut() -> String) -> Result<(PathBuf, File)> {
        for _ in 0..libc::TMP_MAX {
            let path = parent.join(format!(".actions-inputs-{}", next()));
            match File::options()
                .create_new(true)
                .read(true)
                .write(true)
                .mode(0o600)
                .custom_flags(libc::O_NOFOLLOW)
                .open(&path)
            {
                Ok(file) => return Ok((path, file)),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(file_error(path.as_os_str(), e).into()),
            }
        }
        Err("FileExistsError: [Errno 17] No usable temporary file name found".into())
    }

    fn suffix() -> String {
        const ALPHABET: &[u8] = b"abcdefghijklmnopqrstuvwxyz0123456789_";
        let mut bits = uuid::Uuid::new_v4().as_u128() >> 80;
        (0..8)
            .map(|_| {
                let digit = (bits % 37) as usize;
                bits /= 37;
                ALPHABET[digit] as char
            })
            .collect()
    }

    // Drop cannot report a delayed write error. Transfer ownership once and
    // never retry close, even after interruption.
    fn close(file: File) -> io::Result<()> {
        // SAFETY: into_raw_fd relinquishes the only File owning this descriptor.
        if unsafe { libc::close(file.into_raw_fd()) } == 0 {
            Ok(())
        } else {
            Err(io::Error::last_os_error())
        }
    }

    fn finish(first: Result<()>, last: Result<()>) -> Result<()> {
        match (first, last) {
            (Err(a), Err(b)) => Err(format!("{a}{CONTEXT}{b}").into()),
            (Err(e), _) | (_, Err(e)) => Err(e),
            _ => Ok(()),
        }
    }

    fn replace(
        path: &Path,
        temp: &Path,
        mut file: File,
        write: impl FnOnce(&mut File) -> io::Result<()>,
        release: impl FnOnce(File) -> io::Result<()>,
    ) -> Result<()> {
        let written = write(&mut file);
        let closed = release(file);
        let result = if may_replace(written.is_ok(), closed.is_ok()) {
            change(Change::Rename(temp, path))
        } else {
            // fdopen reports stream errors without a filename.
            let stream = |e: io::Error| -> Box<dyn std::error::Error> { stream_error(e).into() };
            finish(written.map_err(stream), closed.map_err(stream))
        };
        cleanup(temp, result)
    }

    fn cleanup(temp: &Path, result: Result<()>) -> Result<()> {
        let cleanup = match fs::remove_file(temp) {
            Err(e) if e.kind() != io::ErrorKind::NotFound => {
                Err(file_error(temp.as_os_str(), e).into())
            }
            _ => Ok(()),
        };
        finish(result, cleanup)
    }

    pub(crate) fn publish(
        root: &Path,
        path: &Path,
        binding: &Value,
        log: &mut Vec<u8>,
        git: impl FnOnce(&Command) -> io::Result<Output>,
        get: impl FnMut(&str) -> Option<OsString>,
    ) -> Result<()> {
        let commit = refresh(root, log, git)?;
        let bytes = record(binding, &commit, get)?;
        let parent = path.parent().expect("workspace marker has a parent");
        change(Change::Mkdir(parent))?;
        let (temp, file) = temporary(parent, suffix)?;
        replace(
            path,
            &temp,
            file,
            |stream| stream.write_all(bytes.as_bytes()),
            close,
        )
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;
        use std::os::unix::{fs::symlink, process::ExitStatusExt};
        use std::process::ExitStatus;

        struct Work(PathBuf);
        impl Work {
            fn new() -> Result<Self> {
                let p = std::env::temp_dir().join(uuid::Uuid::new_v4().to_string());
                fs::create_dir(&p)?;
                Ok(Self(p))
            }
        }
        impl Drop for Work {
            fn drop(&mut self) {
                fs::remove_dir_all(&self.0).unwrap();
            }
        }
        fn reply(stdout: &[u8], code: i32) -> Output {
            Output {
                stdout: stdout.to_vec(),
                stderr: b"child stderr\n".to_vec(),
                status: ExitStatus::from_raw(code << 8),
            }
        }
        fn environment(name: &str) -> Option<OsString> {
            match name {
                "GITHUB_RUN_ID" => Some("017".into()),
                "GITHUB_RUN_ATTEMPT" => Some("01".into()),
                _ => None,
            }
        }
        fn binding() -> Value {
            json!({"schema":"lean-actions-shards-v1","mathlib":"m","os":"darwin","arch":"arm64",
                "config":"c","execution":"e","producer_resume":"p","source_commit":"before"})
        }

        #[test]
        fn decode_precedes_bad_status_and_both_precede_creation() -> Result<()> {
            let root = Work::new()?;
            let marker = root.0.join("missing/resumed.json");
            for (bytes, code, expected) in [
                (
                    &b"line\xff\n"[..],
                    29,
                    "UnicodeDecodeError: 'utf-8' codec can't decode byte 0xff in position 4: invalid start byte",
                ),
                (
                    b"\xe2\x82",
                    0,
                    "UnicodeDecodeError: 'utf-8' codec can't decode bytes in position 0-1: unexpected end of data",
                ),
                (
                    b"ok",
                    29,
                    "subprocess.CalledProcessError: Command '['git', 'rev-parse', '--verify', 'HEAD']' returned non-zero exit status 29.",
                ),
            ] {
                let mut log = Vec::new();
                let error = publish(
                    &root.0,
                    &marker,
                    &binding(),
                    &mut log,
                    |_| Ok(reply(bytes, code)),
                    |_| panic!("owner read before HEAD success"),
                )
                .unwrap_err();
                assert_eq!(error.to_string(), expected);
                assert_eq!(log, b"child stderr\n");
                assert!(!marker.parent().unwrap().exists());
            }
            Ok(())
        }

        #[test]
        fn owner_text_and_numbers_remain_strings_and_use_the_issued_escapes() -> Result<()> {
            let root = Work::new()?;
            let marker = root.0.join("missing/shards/resumed.json");
            for (bytes, encoded) in [
                ("", ""),
                ("\u{1f} \n\t", ""),
                (
                    " \r\n🚀诗/é\"\\\0\u{7f}\rx\r\ny\t\u{8}\u{c}z\u{2028}!\n",
                    r#"\ud83d\ude80\u8bd7/\u00e9\"\\\u0000\u007f\nx\ny\t\b\fz\u2028!"#,
                ),
            ] {
                publish(
                    &root.0,
                    &marker,
                    &binding(),
                    &mut Vec::new(),
                    |_| Ok(reply(bytes.as_bytes(), 0)),
                    environment,
                )?;
                let contents = fs::read_to_string(&marker)?;
                assert!(!contents.contains("\"verification\""));
                assert!(contents.ends_with(&format!("\"owner\": {{\"commit\": \"{encoded}\", \"ref\": \"\", \"run\": \"017\", \"attempt\": \"01\"}}}}\n")));
            }
            Ok(())
        }

        #[test]
        fn exclusive_create_skips_collisions_and_replaces_only_the_destination() -> Result<()> {
            let root = Work::new()?;
            let marker = root.0.join("resumed.json");
            fs::write(&marker, "old")?;
            let existing = root.0.join(".actions-inputs-someuser");
            symlink(&marker, &existing)?;
            fs::write(root.0.join(".actions-inputs-existing"), "original")?;
            symlink(
                root.0.join("missing"),
                root.0.join(".actions-inputs-dangling"),
            )?;
            fs::create_dir(root.0.join(".actions-inputs-occupied"))?;
            let mut suffixes =
                ["someuser", "existing", "dangling", "occupied", "newowner"].into_iter();
            let (temp, file) = temporary(&root.0, || suffixes.next().unwrap().to_owned())?;
            assert_eq!(temp, root.0.join(".actions-inputs-newowner"));
            replace(
                &marker,
                &temp,
                file,
                |f| {
                    f.write_all(b"new")?;
                    assert_eq!(fs::read(&marker)?, b"old");
                    Ok(())
                },
                close,
            )?;
            assert!(!temp.exists());
            assert_eq!(
                fs::read(root.0.join(".actions-inputs-existing"))?,
                b"original"
            );
            assert!(root.0.join(".actions-inputs-dangling").is_symlink());
            assert!(root.0.join(".actions-inputs-occupied").is_dir());
            assert!(existing.is_symlink());
            assert_eq!(fs::read(&existing)?, b"new");
            Ok(())
        }

        #[test]
        fn failed_write_or_close_keeps_the_intervening_marker_and_removes_the_private_file()
        -> Result<()> {
            let root = Work::new()?;
            let path = root.0.join("resumed.json");
            fs::write(&path, b"intervening")?;
            for (write_ok, close_ok) in [(false, true), (true, false), (false, false)] {
                let (temp, file) = temporary(&root.0, suffix)?;
                let error = replace(
                    &path,
                    &temp,
                    file,
                    |f| {
                        f.write_all(b"prefix")?;
                        if write_ok {
                            Ok(())
                        } else {
                            Err(io::Error::from_raw_os_error(libc::ENOSPC))
                        }
                    },
                    |file| {
                        close(file)?;
                        if close_ok {
                            Ok(())
                        } else {
                            Err(io::Error::from_raw_os_error(libc::EIO))
                        }
                    },
                )
                .unwrap_err()
                .to_string();
                let expected = [(!write_ok, libc::ENOSPC), (!close_ok, libc::EIO)]
                    .into_iter()
                    .filter(|(failed, _)| *failed)
                    .map(|(_, errno)| stream_error(io::Error::from_raw_os_error(errno)))
                    .collect::<Vec<_>>()
                    .join(CONTEXT);
                assert_eq!(error, expected);
                assert_eq!(fs::read(&path)?, b"intervening");
                assert!(!temp.exists());
            }
            Ok(())
        }

        #[test]
        fn rename_failure_reports_both_names_and_retry_leaves_unowned_files_alone() -> Result<()> {
            let root = Work::new()?;
            let marker = root.0.join("resumed.json");
            fs::create_dir(&marker)?;
            let previous = root.0.join(".actions-inputs-leftover");
            fs::write(&previous, b"earlier")?;
            let (temp, file) = temporary(&root.0, suffix)?;
            let error = replace(&marker, &temp, file, |f| f.write_all(b"new"), close)
                .unwrap_err()
                .to_string();
            assert!(
                error.contains(&format!("'{}' -> '{}'", temp.display(), marker.display())),
                "{error}"
            );
            assert!(!temp.exists());
            fs::remove_dir(&marker)?;
            publish(
                &root.0,
                &marker,
                &binding(),
                &mut Vec::new(),
                |_| Ok(reply(b"new", 0)),
                environment,
            )?;
            assert_eq!(fs::read(&previous)?, b"earlier");
            assert!(marker.is_file());
            Ok(())
        }

        #[test]
        fn replacing_a_directory_over_an_intervening_file_preserves_both_errors() -> Result<()> {
            let root = Work::new()?;
            let marker = root.0.join("resumed.json");
            fs::write(&marker, b"other")?;
            let (temp, file) = temporary(&root.0, suffix)?;
            let error = replace(
                &marker,
                &temp,
                file,
                |f| f.write_all(b"mine"),
                |file| {
                    close(file)?;
                    // A directory now occupies the temporary name. Both rename
                    // onto a regular file and the finally unlink must fail.
                    fs::remove_file(&temp)?;
                    fs::create_dir(&temp)
                },
            )
            .unwrap_err()
            .to_string();
            let (first, last) = error.split_once(CONTEXT).expect("missing unlink error");
            assert!(
                first.ends_with(&format!("'{}' -> '{}'", temp.display(), marker.display())),
                "{first}"
            );
            assert!(last.ends_with(&format!("'{}'", temp.display())), "{last}");
            assert!(temp.is_dir());
            assert_eq!(fs::read(&marker)?, b"other");
            publish(
                &root.0,
                &marker,
                &binding(),
                &mut Vec::new(),
                |_| Ok(reply(b"new", 0)),
                environment,
            )?;
            assert!(temp.is_dir());
            assert_eq!(
                serde_json::from_slice::<Value>(&fs::read(&marker)?)?["owner"]["commit"],
                "new"
            );
            Ok(())
        }

        #[test]
        fn cleanup_failure_does_not_undo_a_successful_replacement() -> Result<()> {
            let root = Work::new()?;
            let marker = root.0.join("resumed.json");
            let (temp, mut file) = temporary(&root.0, suffix)?;
            file.write_all(b"published")?;
            close(file)?;
            change(Change::Rename(&temp, &marker))?;
            // Replay the observed race between replace and finally unlink.
            fs::create_dir(&temp)?;
            let error = cleanup(&temp, Ok(())).unwrap_err().to_string();
            assert!(error.ends_with(&format!("'{}'", temp.display())), "{error}");
            assert_eq!(fs::read(&marker)?, b"published");
            assert!(temp.is_dir());
            Ok(())
        }
    }
}
