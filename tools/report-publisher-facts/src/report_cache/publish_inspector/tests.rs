#![cfg(not(verus_keep_ghost))]
use super::{
    super::{
        publish_progress::Progress,
        publish_ready::Inspection,
        reuse::{Names, Result},
    },
    materialize,
    native::{prepare_with, run, Transcript},
    prepare,
};
use serde_json::json;
use std::{
    fs,
    os::unix::process::ExitStatusExt,
    process::{Command, ExitStatus},
};

fn names(values: &[&str]) -> Names {
    values.iter().map(|s| (*s).to_owned()).collect()
}

fn shell(script: &str) -> Command {
    let mut command = Command::new("/bin/sh");
    command.args(["-c", script]);
    command
}

#[test]
fn only_the_scoped_archive_modules_reach_lake_in_qualified_order() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path();
    let requested = names(&["A", "B"]);
    prepare(root, &requested, None)?;
    fs::create_dir_all(root.join(".lake/packages/mathlib/Archive"))?;
    prepare(root, &Names::new(), None)?;
    let imports = json!({
        "A":["ArchiveX","Mathlib.Init"],
        "B":["Archive.Sensitivity","Archive","Archive.Sensitivity"],
        "Unrelated":["Archive.Other"]
    });
    prepare_with(root, &names(&["A"]), Some(&imports), |_| {
        panic!("no Archive")
    })?;
    for malformed in [json!({}), json!({"A":[],"B":[false]})] {
        assert!(prepare_with(root, &requested, Some(&malformed), |_| panic!(
            "bad imports"
        ))
        .is_err());
    }
    let mut called = 0;
    for code in [0, 1] {
        let result = prepare_with(root, &requested, Some(&imports), |cmd| {
            called += 1;
            assert_eq!(cmd.get_current_dir(), Some(root));
            assert_eq!(cmd.get_program(), "lake");
            assert_eq!(
                cmd.get_args().collect::<Vec<_>>(),
                [
                    "-d",
                    "tools/lean-inspector-reg",
                    "--no-cache",
                    "build",
                    "@mathlib/+Archive:leanArts",
                    "@mathlib/+Archive.Sensitivity:leanArts"
                ]
            );
            Ok(ExitStatus::from_raw(code << 8))
        });
        assert_eq!(result.is_ok(), code == 0);
    }
    assert_eq!(called, 2);
    Ok(())
}

#[test]
fn merges_both_descriptors_and_keeps_the_original_python_request() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let mut stream = Vec::new();
    let action = shell("cat > request; printf 'ok'; printf 'err' >&2; printf '\\377done'");
    let result = run(
        dir.path(),
        action,
        &names(&["X", "A", "測", "🦀"]),
        &names(&["B", "A"]),
        |chunk, _| {
            stream.extend_from_slice(chunk);
            Ok(())
        },
    )?;
    assert!(matches!(result, Inspection::Built));
    assert_eq!(
        fs::read_to_string(dir.path().join("request"))?,
        r#"{"reports": ["A", "X", "\u6e2c", "\ud83e\udd80"], "inputs": ["A", "B"]}"#
    );
    assert_eq!(stream, "okerr�done".as_bytes());
    Ok(())
}

#[test]
fn emits_valid_text_before_eof_and_preserves_incomplete_scalars_between_reads() -> Result<()> {
    let mut log = Transcript::default();
    for (raw, visible) in [
        (b"start\xf0".as_slice(), "start"),
        (&[0x9f, 0xa6], ""),
        (&[0x80, 0xff, b'X', 0xe2, 0x82], "🦀�X"),
        (&[b'Y', 0xed, 0xa0], "�Y"),
        (&[0x80, 0xc2], "���"),
        (&[], "�"),
    ] {
        let mut output = Vec::new();
        log.chunk(raw, |b| {
            output.extend_from_slice(b);
            Ok(())
        })?;
        assert_eq!(output, visible.as_bytes());
    }
    Ok(())
}

const MISSING: &str = "✖ [2/298] Building OmegaBuild.Commands\nerror: target is out-of-date and needs to be rebuilt\nSome required targets logged failures:\n- OmegaBuild.Commands\nerror: build failed\n";

#[test]
fn only_complete_small_failed_transcripts_can_be_deferred() -> Result<()> {
    let limit = 2 * 1024 * 1024;
    for (size, code, extra) in [
        (limit, 1, ""),
        (limit + 1, 1, ""),
        (limit, 0, ""),
        (limit, 1, "error: invalid provenance\n"),
    ] {
        let mut log = Transcript::default();
        let mut output = Vec::new();
        let prefix = "x".repeat(size - MISSING.len() - 1 - extra.len());
        let document = format!("{prefix}\n{extra}{MISSING}");
        for data in document.as_bytes().chunks(65_536) {
            log.chunk(data, |bytes| {
                output.extend_from_slice(bytes);
                Ok(())
            })?;
        }
        assert_eq!(output, document.as_bytes());
        let result = log.outcome(ExitStatus::from_raw(code << 8));
        if code == 0 {
            assert!(matches!(result, Ok(Inspection::Built)));
        } else if size == limit && extra.is_empty() {
            assert!(matches!(result, Ok(Inspection::PrebuiltMiss)));
        } else {
            assert!(result.is_err());
        }
    }
    Ok(())
}

#[test]
fn a_broken_diagnostic_consumer_still_allows_the_writer_to_clean_up() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let command = shell(
        "trap 'dd if=/dev/zero bs=4096 count=256 >&2 2>/dev/null; echo cleaned > done; exit 0' TERM
         printf ready
         while :; do :; done",
    );
    let result = run(
        dir.path(),
        command,
        &names(&["A"]),
        &Names::new(),
        |_, _| Err("consumer stopped".into()),
    );
    assert_eq!(
        result.err().expect("output failure").to_string(),
        "consumer stopped"
    );
    assert_eq!(fs::read_to_string(dir.path().join("done"))?, "cleaned\n");
    Ok(())
}

#[test]
fn a_failed_inspection_releases_the_progress_slot_before_retry() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let root = dir.path();
    fs::create_dir_all(root.join(".lake/build/lean-inspector/modules"))?;
    let assigned = names(&["A"]);
    let progress = Progress::new(1, assigned.clone())?;
    for command in [shell("exit 1"), Command::new(root.join("absent"))] {
        assert!(materialize(root, command, &assigned, &Names::new(), &progress).is_err());
    }
    let write = shell("echo changed > .lake/build/lean-inspector/modules/A.zip");
    assert!(matches!(
        materialize(root, write, &assigned, &Names::new(), &progress)?,
        Inspection::Built
    ));
    Ok(())
}
