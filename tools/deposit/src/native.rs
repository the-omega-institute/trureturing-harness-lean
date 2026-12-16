//! Prepare a complete Golden plan from one checked inventory and report.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (header && claim_path && digest)
))]
fn bound(header: bool, claim_path: bool, digest: bool) -> bool {
    header && claim_path && digest
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use runtime::{folded, header_report, prepare};

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use crate::{
        archive, closure, interface, lean_imports, scope, snapshot, state, truth, utility,
    };
    use base64::{engine::general_purpose::STANDARD, Engine};
    use serde::Serialize;
    use sha2::{Digest, Sha256};
    use std::collections::{BTreeMap, HashSet};
    use std::fs::File;
    use std::io::{Seek, Write};
    use std::path::Path;
    use std::process::Command;

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Sources = BTreeMap<String, String>;

    fn is_interface(path: &str) -> bool {
        path.starts_with("tools/lean-inspector-interface/") && path.ends_with(".lean")
    }

    // OrdinalIgnoreCase uses simple uppercase mapping, without expansions.
    pub(crate) fn folded(path: &str) -> String {
        path.chars()
            .map(|c| {
                let mut upper = c.to_uppercase();
                let first = upper.next().unwrap();
                if upper.next().is_some() || !c.is_ascii() && first.is_ascii() {
                    c
                } else {
                    first
                }
            })
            .collect()
    }

    fn insert(
        request: &mut scope::Inventory,
        seen: &mut HashSet<String>,
        path: String,
        bytes: Option<Vec<u8>>,
    ) -> Result<()> {
        if !seen.insert(folded(&path)) {
            return Err(format!("Repository path is duplicated or case-colliding: {path}.").into());
        }
        if let Some(bytes) = bytes {
            let opaque = path.starts_with("docs/develop/theory/")
                || path
                    .strip_prefix("Meta/Digestion/atoms/sha256/")
                    .is_some_and(|s| state::address(&format!("sha256:{s}")));
            let text = if opaque {
                String::new()
            } else {
                String::from_utf8(bytes)
                    .map_err(|_| format!("Repository file must be strict UTF-8: {path}."))?
            };
            if path == "lean-report-inputs.json" {
                request.manifest = Some(text);
            } else if path.ends_with(".lean") {
                request.supplied.insert(path.clone(), text);
            }
        }
        request.paths.insert(path);
        Ok(())
    }

    fn collect(targets: Vec<String>, captured: Option<&Sources>) -> Result<scope::Scope> {
        let tool =
            std::env::var_os("TRURETURING_FROZEN_INTERFACE_INVENTORY").filter(|v| !v.is_empty());
        let mut request = scope::Inventory {
            targets,
            paths: Default::default(),
            manifest: None,
            supplied: Default::default(),
            unavailable: Default::default(),
        };
        let mut seen = HashSet::new();
        let mut listed = false;
        let mut installed = Vec::new();
        for row in snapshot::capture(false)? {
            let interface = is_interface(&row.path);
            listed |= interface;
            if row.mode.is_none() {
                continue;
            }
            let bytes = row.body.map(|b| STANDARD.decode(b)).transpose()?;
            if interface && tool.is_some() {
                installed.push(interface::Source {
                    path: row.path,
                    bytes: bytes.ok_or("missing interface bytes")?,
                });
            } else {
                insert(&mut request, &mut seen, row.path, bytes)?;
            }
        }
        if let Some(tool) = tool {
            let aggregate = request.paths.contains("Meta/tools-release.json");
            let inputs = interface::Request {
                aggregate,
                listed,
                installed,
            };
            for row in interface::sources(inputs, Path::new(&tool))? {
                insert(&mut request, &mut seen, row.path, Some(row.bytes))?;
            }
        }
        if let Some(captured) = captured {
            for (path, text) in captured.iter().filter(|(path, _)| path.ends_with(".lean")) {
                request.supplied.insert(path.clone(), text.clone());
            }
        }
        let mut supplied = request.supplied.clone();
        let mut selected = scope::collect(&File::open(".")?, request)?;
        selected.loaded.append(&mut supplied);
        Ok(selected)
    }

    fn hash(source: &str) -> String {
        format!("sha256:{:x}", Sha256::digest(source.as_bytes()))
    }

    fn validate(row: &closure::ReportModule, sources: &Sources) -> Result<()> {
        let source = sources
            .get(&row.source_path)
            .ok_or("missing scoped source")?;
        row.validate_closure()?;
        if let Some(e) = &row.utility_refutation {
            let pair = (e.claim_gid.as_str(), e.result_gid.as_str());
            let (module, _) = e.claim_gid.rsplit_once('.').ok_or("invalid claim GID")?;
            let path = format!("{module}.lean");
            if !e.extra.is_empty()
                || !super::bound(
                    utility::refutation(source) == Some(pair),
                    e.claim_source_path == path,
                    sources
                        .get(&path)
                        .is_some_and(|claim| hash(claim) == e.claim_source_sha256),
                )
            {
                return Err(format!(
                    "invalid utility refutation evidence for {}",
                    row.source_path
                )
                .into());
            }
        }
        Ok(())
    }

    #[derive(Serialize)]
    struct Identity<'a> {
        module: &'a str,
        source_path: &'a str,
        source_sha256: &'a str,
        imports: &'a [String],
    }

    fn verify(scope: &scope::Scope, report: &closure::Report) -> Result<()> {
        if scope.paths.len() != report.modules.len() {
            return Err("incomplete Golden report".into());
        }
        let mut expected = Vec::new();
        for path in &scope.paths {
            let text = scope.loaded.get(path).ok_or("missing scoped source")?;
            let name = path
                .strip_suffix(".lean")
                .ok_or("invalid scoped path")?
                .replace('/', ".");
            let mut imports = lean_imports::report_imports(text)?;
            imports.sort_by(|a, b| a.encode_utf16().cmp(b.encode_utf16()));
            expected.push((name, path, hash(text), imports));
        }
        expected.sort_by(|a, b| a.0.cmp(&b.0));
        let mut input = tempfile::tempfile()?;
        serde_json::to_writer(
            &mut input,
            &expected
                .iter()
                .map(|(module, source_path, source_sha256, imports)| Identity {
                    module,
                    source_path,
                    source_sha256,
                    imports,
                })
                .collect::<Vec<_>>(),
        )?;
        writeln!(input)?;
        for row in &report.modules {
            validate(row, &scope.loaded)?;
            serde_json::to_writer(
                &mut input,
                &Identity {
                    module: &row.module,
                    source_path: &row.source_path,
                    source_sha256: &row.source_sha256,
                    imports: &row.imports,
                },
            )?;
            writeln!(input)?;
        }
        input.rewind()?;
        let verifier = std::env::current_exe()?.with_file_name("trureturing-scoped-report");
        let result = Command::new(verifier)
            .arg("--verify-identities")
            .stdin(input)
            .output()?;
        if !result.status.success() || result.stdout != b"accepted\n".repeat(expected.len()) {
            return Err(format!(
                "Golden report verification failed: {}",
                String::from_utf8_lossy(&result.stderr)
            )
            .into());
        }
        Ok(())
    }

    pub fn header_report(path: &Path, target: &str, captured: &Sources) -> Result<closure::Report> {
        let scope = collect(vec![target.to_owned()], Some(captured))?;
        let (report, _) = archive::verified(path, &HashSet::from([target.to_owned()]))?;
        verify(&scope, &report)?;
        Ok(report)
    }

    pub fn prepare(path: &Path, targets: &[&str], mode: state::Mode) -> Result<Vec<u8>> {
        if !std::env::current_exe()?
            .with_file_name("trureturing-scoped-report")
            .is_file()
        {
            return Err("missing installed Golden report verifier".into());
        }
        let mut scope = collect(targets.iter().map(|s| s.to_string()).collect(), None)?;
        let targets = scope.targets.iter().cloned().collect();
        let (report, _) = archive::verified(path, &targets)?;
        verify(&scope, &report)?;
        let mut rows = Vec::new();
        for row in report.modules {
            if !targets.contains(&row.source_path) {
                continue;
            }
            let source = scope
                .loaded
                .remove(&row.source_path)
                .ok_or("missing target source")?;
            rows.push(truth::Module {
                path: row.source_path,
                source,
                imports: row.imports,
                declarations: row
                    .declarations
                    .into_iter()
                    .map(|d| truth::Declaration {
                        name_key: d.name_key,
                        kind: d.kind,
                        statement_id: d.statement_id,
                        include_in_statement: d.include_in_statement,
                        axioms: d.axioms,
                        type_sha256: d.type_sha256,
                    })
                    .collect(),
            });
        }
        if rows.len() != targets.len() {
            return Err("incomplete Golden selection".into());
        }
        rows.sort_by(|a, b| a.path.cmp(&b.path));
        state::plans(rows, mode)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;

        #[test]
        fn bind_refutation_to_current_header_and_claim_bytes() {
            let path = "D5/S0/Carrier/Probe.lean";
            let other = "D5/S0/Carrier/Other.lean";
            let claim = "D5/S0/Carrier/Other.value";
            let result = "D5/S0/Carrier/Probe.result";
            let source = format!("/- GID: D5/S0/Carrier/Probe\n   generality: G\n   mirror-B: B\n   mirror-E: E\n   anchors: []\n   utility: kind=certified-instance; basis=refutes=gid:{claim}; result={result}; claim={claim}\n   digest: x -/\nbody\n");
            let sources = Sources::from([(path.into(), source), (other.into(), "claim".into())]);
            let mut row = json!({
                "module":"D5.S0.Carrier.Probe", "source_path":path,
                "source_sha256":hash(&sources[path]), "imports":[], "declarations":[],
                "utility_refutation":{"claim_gid":claim,"result_gid":result,"claim_source_path":other,
                    "claim_source_sha256":hash("claim"),"is_closed_negation":false}
            });
            let valid = |r| validate(&serde_json::from_value(r).unwrap(), &sources).is_ok();
            assert!(valid(row.clone()));
            for key in [
                "claim_gid",
                "result_gid",
                "claim_source_path",
                "claim_source_sha256",
                "extra",
            ] {
                let mut bad = row.clone();
                bad["utility_refutation"][key] = json!("stale");
                assert!(!valid(bad));
            }
            row["utility_refutation"]["is_closed_negation"] = json!("yes");
            assert!(serde_json::from_value::<closure::ReportModule>(row).is_err());
        }

        #[test]
        fn report_imports_preserve_prelude_and_do_not_change_scope_imports() {
            assert_eq!(
                lean_imports::report_imports("module\nprelude\nimport B").unwrap(),
                ["B"]
            );
            assert_eq!(
                lean_imports::report_imports("import Init\nimport B").unwrap(),
                ["Init", "B"]
            );
            assert_eq!(
                lean_imports::report_imports("import B").unwrap(),
                ["Init", "B"]
            );
            assert_eq!(lean_imports::imports("import B").unwrap(), ["B"]);
        }

        #[test]
        fn decode_rejects_case_collisions_and_bad_utf8_except_opaque_history() {
            let mut request: scope::Inventory = serde_json::from_value(json!({
                "paths":[], "targets":[], "supplied":{}, "unavailable":[]
            }))
            .unwrap();
            let mut seen = HashSet::new();
            let mut add = |path: &str, bytes| insert(&mut request, &mut seen, path.into(), bytes);
            add("D5/A.lean", None).unwrap();
            assert!(add("d5/a.lean", None).is_err());
            assert!(add("lean-toolchain", Some(vec![255])).is_err());
            add("docs/develop/theory/old", Some(vec![255])).unwrap();
            add(
                &format!("Meta/Digestion/atoms/sha256/{}", "a".repeat(64)),
                Some(vec![255]),
            )
            .unwrap();
            assert!(add("Meta/Digestion/atoms/sha256/bad", Some(vec![255])).is_err());
        }
    }
}
