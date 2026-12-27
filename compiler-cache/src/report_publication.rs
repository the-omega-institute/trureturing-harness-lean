//! Wait for a split compiler release or confirm the Report for that exact source.
use crate::publication_policy::{equal_bytes, joined};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[derive(Clone, Copy)]
pub(crate) enum Check {
    Compiler,
    Report,
}

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
enum Action {
    Wait,
    Ready,
    Confirmed,
    Reject,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Wait) == (check is Compiler && valid is None),
    (result is Ready) == (check is Compiler && valid == Some(true)),
    (result is Confirmed) == (check is Report && valid == Some(true)),
    (result is Reject) == (valid == Some(false) || (check is Report && valid is None)),
))]
fn decide(check: Check, valid: Option<bool>) -> Action {
    match (check, valid) {
        (Check::Compiler, None) => Action::Wait,
        (Check::Compiler, Some(true)) => Action::Ready,
        (Check::Report, Some(true)) => Action::Confirmed,
        _ => Action::Reject,
    }
}

struct Header<'a> {
    schema: &'a [u8],
    source: &'a [u8],
    version: &'a [u8],
    kind: &'a [u8],
    compiler: &'a [u8],
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (
    header.schema@ == "lean-module-shards-v1".spec_bytes()
    && header.source@ == source@ && header.version@ == tag@
    && if report {
        let prefix = "lean-modules-".spec_bytes();
        header.kind@ == "report".spec_bytes()
        && header.compiler@.len() == prefix.len() + source@.len()
        && header.compiler@.subrange(0, prefix.len() as int) == prefix
        && header.compiler@.subrange(prefix.len() as int, header.compiler@.len() as int) == source@
    } else { header.kind@ == "compiler".spec_bytes() }
)))]
fn matches_index(header: &Header<'_>, report: bool, source: &[u8], tag: &[u8]) -> bool {
    equal_bytes(header.schema, "lean-module-shards-v1".as_bytes())
        && equal_bytes(header.source, source)
        && equal_bytes(header.version, tag)
        && if report {
            equal_bytes(header.kind, "report".as_bytes())
                && joined(header.compiler, "lean-modules-".as_bytes(), source)
        } else {
            equal_bytes(header.kind, "compiler".as_bytes())
        }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::INDEX_ASSET;
    use crate::compiler_pin::runtime::{PinResult, Reads, append, dev_tip};
    use crate::pin_selection::runtime::{exact_release, marker_source, promoted_index, uploaded};
    use crate::pin_transport::runtime::Github;
    use crate::publication_policy::{addressed_tag, commit_id};
    use std::{
        env, ffi::OsStr, fs::OpenOptions, io::Write, path::PathBuf, process::ExitCode,
        time::Duration,
    };

    pub(crate) fn exact_object(
        reads: &impl Reads,
        tag: &str,
    ) -> PinResult<Option<serde_json::Value>> {
        let name = format!("refs/tags/{tag}");
        let refs = reads.api(&format!("git/matching-refs/tags/{tag}"))?;
        let mut object = None;
        for row in refs.as_array().ok_or("invalid publication refs")? {
            if row["ref"].as_str().ok_or("missing reference name")? == name {
                if object.is_some() {
                    return Err("duplicate publication ref".into());
                }
                object = Some(&row["object"]);
            }
        }
        Ok(object.cloned())
    }

    pub(crate) fn valid_index(
        index: &serde_json::Value,
        report: bool,
        source: &str,
        tag: &str,
    ) -> bool {
        let bytes = |name: &str| index[name].as_str().unwrap_or_default().as_bytes();
        let header = Header {
            schema: bytes("schema"),
            source: bytes("source"),
            version: bytes("version"),
            kind: bytes("kind"),
            compiler: bytes("compiler_version"),
        };
        matches_index(&header, report, source.as_bytes(), tag.as_bytes())
    }

    // Missing and staged versions may advance. An invalid publication is terminal.
    fn observe(
        reads: &impl Reads,
        source: &str,
        tag: &str,
        report: bool,
    ) -> PinResult<Option<bool>> {
        let Some(object) = exact_object(reads, tag)? else {
            return Ok(None);
        };
        let assets = exact_release(reads, tag, source, &object)?;
        let marker = if uploaded(&assets, INDEX_ASSET)?.is_some() {
            marker_source(reads, report)?
        } else {
            None
        };
        let Some(index) = promoted_index(reads, tag, source, &assets, marker.as_deref(), report)?
        else {
            return Ok(None);
        };
        Ok(Some(valid_index(&index, report, source, tag)))
    }

    fn check_source(
        reads: &impl Reads,
        source: &str,
        check: Check,
        sleep: impl Fn(Duration),
    ) -> PinResult<Action> {
        if !commit_id(source.as_bytes()) {
            return Err("invalid report source".into());
        }
        let tip = dev_tip(reads)?;
        // The verified history reader requires the lower bound on the first-parent chain.
        reads.history(&tip, Some(source))?;
        let report = matches!(check, Check::Report);
        let suffix = if report { "-report" } else { "" };
        let tag = format!("lean-modules-{source}{suffix}");
        if !addressed_tag(tag.as_bytes(), source.as_bytes(), report) {
            return Err("invalid source tag".into());
        }
        loop {
            match decide(check, observe(reads, source, &tag, report)?) {
                Action::Wait => sleep(Duration::from_secs(60)),
                Action::Reject => {
                    return Err(format!("expected a published split index for {tag}").into());
                }
                result => return Ok(result),
            }
        }
    }

    fn execute(check: Check, source: &OsStr) -> PinResult<()> {
        let temp = PathBuf::from(env::var_os("RUNNER_TEMP").ok_or("missing RUNNER_TEMP")?);
        if !temp.is_absolute() {
            return Err("invalid runner temp directory".into());
        }
        let reads = Github::new(
            &env::var("GITHUB_REPOSITORY")?,
            &env::var("GITHUB_SERVER_URL")?,
            &temp,
        );
        let source = source.to_str().ok_or("invalid report source")?;
        if check_source(&reads, source, check, std::thread::sleep)? == Action::Ready {
            let output =
                PathBuf::from(env::var_os("GITHUB_OUTPUT").ok_or("missing GITHUB_OUTPUT")?);
            if !output.is_absolute() {
                return Err("invalid output path".into());
            }
            let mut file = OpenOptions::new().append(true).open(output)?;
            append(&mut file, "ready=true\n")?;
        }
        Ok(())
    }

    pub(crate) fn run(check: Check, source: &OsStr) -> ExitCode {
        match execute(check, source) {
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
        use serde_json::{Value, json};
        use sha2::{Digest, Sha256};
        use std::{cell::Cell, path::Path};

        const SOURCE: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        const TAG: &str = "lean-modules-aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";

        struct Compiler {
            round: Cell<usize>,
            conflict: bool,
        }

        fn index() -> Vec<u8> {
            serde_json::to_vec(&json!({
                "schema": "lean-module-shards-v1", "version": TAG, "source": SOURCE, "kind": "compiler"
            })).unwrap()
        }

        impl Reads for Compiler {
            fn api(&self, endpoint: &str) -> PinResult<Value> {
                if endpoint == "branches/dev" {
                    assert_eq!(self.round.get(), 0);
                    return Ok(json!({"protected":true, "commit":{"sha": SOURCE}}));
                }
                if endpoint == "git/matching-refs/heads/lean-modules-published" {
                    assert_eq!(self.round.get(), 4);
                    return Ok(json!([]));
                }
                assert_eq!(endpoint, format!("git/matching-refs/tags/{TAG}"));
                let round = self.round.get() + 1;
                self.round.set(round);
                let row = json!({"ref":format!("refs/tags/{TAG}"), "object":{"type":"commit","sha":SOURCE}});
                Ok(match round {
                    1 => json!([]),
                    2 if self.conflict => json!([row, row]),
                    2..=4 => json!([row]),
                    _ => panic!("unexpected extra read"),
                })
            }

            fn history(&self, tip: &str, marker: Option<&str>) -> PinResult<Vec<String>> {
                assert_eq!((tip, marker), (SOURCE, Some(SOURCE)));
                Ok(vec![])
            }

            fn optional(&self, endpoint: &str) -> PinResult<Option<Value>> {
                assert_eq!(endpoint, format!("releases/tags/{TAG}"));
                let name = match self.round.get() {
                    2 => return Ok(None),
                    3 => "candidate-index.json",
                    4 => "index.json",
                    _ => panic!("unexpected release read"),
                };
                let data = index();
                Ok(Some(
                    json!({"tag_name":TAG, "draft":false, "prerelease":false, "assets":[{
                        "name":name, "state":"uploaded", "id":8, "label":"verified-compiler-index",
                        "size":data.len(), "digest":format!("sha256:{:x}", Sha256::digest(data))
                    }]}),
                ))
            }

            fn asset(&self, id: u64) -> PinResult<Vec<u8>> {
                assert_eq!((self.round.get(), id), (4, 8));
                Ok(index())
            }

            fn pages(&self, _: &str) -> PinResult<Vec<Value>> {
                panic!("must query only the named version")
            }
            fn download(&self, _: &str, _: &str, _: &Path) -> PinResult<()> {
                panic!("must not read a workflow artifact")
            }
        }

        #[test]
        fn compiler_waits_for_exact_split_publication() {
            let reads = Compiler {
                round: Cell::new(0),
                conflict: false,
            };
            let elapsed = Cell::new(Duration::ZERO);
            let ready = check_source(&reads, SOURCE, Check::Compiler, |delay| {
                assert_eq!(delay, Duration::from_secs(60));
                elapsed.set(elapsed.get() + delay);
            })
            .unwrap();
            assert_eq!(ready, Action::Ready);
            assert_eq!(elapsed.get(), Duration::from_secs(180));
            assert_eq!(reads.round.get(), 4);
        }

        #[test]
        fn duplicate_tag_ends_the_wait() {
            let reads = Compiler {
                round: Cell::new(0),
                conflict: true,
            };
            let refuse = |_| panic!("invalid source must not wait");
            assert!(check_source(&reads, "bad", Check::Compiler, refuse).is_err());
            assert_eq!(reads.round.get(), 0);
            let err = check_source(&reads, SOURCE, Check::Compiler, |_| {
                assert_eq!(reads.round.get(), 1);
            })
            .unwrap_err();
            assert_eq!(err.to_string(), "duplicate publication ref");
            assert_eq!(reads.round.get(), 2);
        }
    }
}
