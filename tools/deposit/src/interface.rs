//! Select the interface snapshot before the report is opened.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(read => ensures
    read == (aggregate || (!listed && !present))
))]
fn needs_inventory(aggregate: bool, listed: bool, present: bool) -> bool {
    aggregate || !(listed || present)
}

#[cfg_attr(verus_keep_ghost, verus_spec(replace => ensures
    replace == (!aggregate || !present || identical)
))]
fn use_issued(aggregate: bool, present: bool, identical: bool) -> bool {
    !(aggregate && present && !identical)
}

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super::*;
    use serde::Deserialize;
    use std::collections::BTreeMap;
    use std::error::Error;
    use std::io::Read;
    use std::path::Path;
    use std::process::{Command, Stdio};

    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    pub(crate) struct Request {
        pub aggregate: bool,
        pub listed: bool,
        pub installed: Vec<Source>,
    }

    #[derive(Deserialize)]
    #[cfg_attr(test, derive(Debug, PartialEq, Clone))]
    pub(crate) struct Source {
        pub path: String,
        pub bytes: Vec<u8>,
    }

    fn index(rows: &[Source]) -> Result<BTreeMap<&str, &[u8]>> {
        let mut sources = BTreeMap::new();
        for Source { path, bytes } in rows {
            if !path.starts_with("tools/lean-inspector-interface/")
                || !path.ends_with(".lean")
                || path.contains(['\\', '\0'])
                || path.split('/').any(|part| matches!(part, "" | "." | ".."))
            {
                return Err(format!("invalid frozen interface source path: {path}").into());
            }
            if sources.insert(path.as_str(), bytes.as_slice()).is_some() {
                return Err(format!("duplicate frozen interface source: {path}").into());
            }
        }
        Ok(sources)
    }

    fn inventory_command(tool: &Path) -> Result<Command> {
        if !tool.is_absolute() {
            return Err(
                "the frozen interface inventory requires an absolute executable path".into(),
            );
        }
        let mut command = Command::new(tool);
        command
            .arg("--ledger-sources")
            .arg(std::env::current_dir()?)
            .stdin(Stdio::null())
            .stdout(Stdio::piped());
        Ok(command)
    }

    // The caller applies the hang budget to the whole process tree.
    fn inventory(tool: &Path) -> Result<Vec<u8>> {
        let mut child = inventory_command(tool)?.spawn()?;
        const LIMIT: u64 = 16 * 1024 * 1024;
        let mut bytes = vec![];
        let read = child
            .stdout
            .take()
            .unwrap()
            .take(LIMIT + 1)
            .read_to_end(&mut bytes);
        if read.is_err() || bytes.len() as u64 > LIMIT {
            let _ = child.kill();
            let _ = child.wait();
            read?;
            return Err("frozen interface inventory exceeded its output limit".into());
        }
        if !child.wait()?.success() {
            return Err("frozen interface inventory failed".into());
        }
        Ok(bytes)
    }

    fn select(request: Request, load: impl FnOnce() -> Result<Vec<u8>>) -> Result<Vec<Source>> {
        let local = index(&request.installed)?;
        let present = !local.is_empty();
        if !needs_inventory(request.aggregate, request.listed, present) {
            return Ok(request.installed);
        }
        let rows: Vec<Source> = serde_json::from_slice(&load()?)?;
        let issued = index(&rows)?;
        if issued.is_empty() {
            return Err("the frozen interface inventory returned no sources".into());
        }
        if use_issued(request.aggregate, present, local == issued) {
            Ok(rows)
        } else {
            Ok(request.installed)
        }
    }

    pub(crate) fn sources(request: Request, tool: &Path) -> Result<Vec<Source>> {
        select(request, || inventory(tool))
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        fn row(name: &str, byte: u8) -> Source {
            Source {
                path: format!("tools/lean-inspector-interface/{name}.lean"),
                bytes: vec![byte],
            }
        }

        fn input(aggregate: bool, listed: bool, installed: Vec<Source>) -> Request {
            Request {
                aggregate,
                listed,
                installed,
            }
        }

        #[test]
        fn standalone_entries_and_inventory_tombstones_do_not_call_the_reader() {
            for request in [
                input(false, false, vec![row("A", 1)]),
                input(false, true, vec![]),
            ] {
                let expected = if request.listed {
                    vec![]
                } else {
                    vec![row("A", 1)]
                };
                assert_eq!(
                    select(request, || panic!("unexpected inventory")).unwrap(),
                    expected
                );
            }
        }

        #[test]
        fn bundled_inputs_keep_local_bytes_unless_the_entire_map_matches() {
            let bytes = br#"[{"path":"tools/lean-inspector-interface/A.lean","bytes":[1]}]"#;
            let load = || Ok(bytes.to_vec());
            for request in [
                input(false, false, vec![]),
                input(true, true, vec![]),
                input(true, false, vec![row("A", 1)]),
            ] {
                assert_eq!(select(request, load).unwrap(), [row("A", 1)]);
            }
            for rows in [
                vec![row("A", 2)],
                vec![row("B", 1)],
                vec![row("A", 1), row("B", 1)],
            ] {
                let expected = rows.clone();
                assert_eq!(select(input(true, true, rows), load).unwrap(), expected);
            }
        }

        #[test]
        fn inventory_uses_the_invoking_directory_and_propagates_failure() {
            let path = Path::new("/private/issued inventory");
            assert!(inventory_command(Path::new("untrusted")).is_err());
            let cmd = inventory_command(path).unwrap();
            assert_eq!(cmd.get_program(), path);
            assert!(cmd.get_args().eq([
                Path::new("--ledger-sources"),
                std::env::current_dir().unwrap().as_path()
            ]));
            assert!(select(input(false, false, vec![]), || Err("reader failed".into())).is_err());
        }

        #[test]
        fn malformed_issued_sources_fail_even_with_local_files() {
            for bytes in [
                "[]",
                "null",
                r#"[{"path":"tools/lean-inspector-interface/../A.lean","bytes":[]}]"#,
                r#"[{"path":"D5/A.lean","bytes":[]}]"#,
                r#"[{"path":"tools/lean-inspector-interface/A.lean","bytes":[256]}]"#,
                r#"[{"path":"tools/lean-inspector-interface/A.lean","bytes":[]},{"path":"tools/lean-inspector-interface/A.lean","bytes":[]}]"#,
            ] {
                assert!(select(input(true, false, vec![row("B", 2)]), || Ok(bytes
                    .as_bytes()
                    .to_vec()))
                .is_err());
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use runtime::{sources, Request, Source};
