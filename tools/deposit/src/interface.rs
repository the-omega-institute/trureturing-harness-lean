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
    use std::io::{Read, Write};
    use std::path::Path;
    use std::process::{Command, Stdio};

    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    pub(crate) struct Request {
        pub aggregate: bool,
        pub listed: bool,
        pub installed: Vec<Source>,
    }

    #[derive(Clone, Deserialize)]
    pub(crate) struct Source {
        pub path: String,
        pub bytes: Vec<u8>,
    }

    fn index(rows: Vec<Source>) -> Result<BTreeMap<String, Vec<u8>>> {
        let mut sources = BTreeMap::new();
        for Source { path, bytes } in rows {
            if !path.starts_with("tools/lean-inspector-interface/")
                || !path.ends_with(".lean")
                || path.contains(['\\', '\0'])
                || path.split('/').any(|part| matches!(part, "" | "." | ".."))
            {
                return Err(format!("invalid frozen interface source path: {path}").into());
            }
            if sources.insert(path.clone(), bytes).is_some() {
                return Err(format!("duplicate frozen interface source: {path}").into());
            }
        }
        Ok(sources)
    }

    // The caller applies the hang budget to the whole process tree.
    fn inventory(tool: &Path) -> Result<Vec<u8>> {
        if !tool.is_absolute() {
            return Err(
                "the frozen interface inventory requires an absolute executable path".into(),
            );
        }
        let mut child = Command::new(tool)
            .arg("--ledger-sources")
            .arg(std::env::current_dir()?)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .spawn()?;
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

    fn select(request: Request, load: impl FnOnce() -> Result<Vec<u8>>) -> Result<Option<Vec<u8>>> {
        let local = index(request.installed)?;
        let present = !local.is_empty();
        if !needs_inventory(request.aggregate, request.listed, present) {
            return Ok(None);
        }
        let bytes = load()?;
        let issued = index(serde_json::from_slice(&bytes)?)?;
        if issued.is_empty() {
            return Err("the frozen interface inventory returned no sources".into());
        }
        Ok(use_issued(request.aggregate, present, local == issued).then_some(bytes))
    }

    pub(crate) fn sources(request: Request, tool: &Path) -> Result<Vec<Source>> {
        let local = request.installed.clone();
        match select(request, || inventory(tool))? {
            Some(bytes) => Ok(serde_json::from_slice(&bytes)?),
            None => Ok(local),
        }
    }

    pub fn snapshot(reader: impl Read, mut output: impl Write, tool: &Path) -> Result<()> {
        let selected = select(serde_json::from_reader(reader)?, || inventory(tool))?;
        output.write_all(selected.as_deref().unwrap_or(b"null"))?;
        Ok(())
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
                assert!(select(request, || panic!("unexpected inventory"))
                    .unwrap()
                    .is_none());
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
                assert_eq!(select(request, load).unwrap().unwrap(), bytes);
            }
            for rows in [
                vec![row("A", 2)],
                vec![row("B", 1)],
                vec![row("A", 1), row("B", 1)],
            ] {
                assert!(select(input(true, true, rows), load).unwrap().is_none());
            }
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
pub(crate) use runtime::{snapshot, sources, Request, Source};
