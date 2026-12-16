#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (ordinary && !refutes)
))]
fn ordinary_banned(ordinary: bool, refutes: bool) -> bool {
    ordinary && !refutes
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (previous_ordinary && !current_ordinary && unchanged)
))]
fn downgrade(previous_ordinary: bool, current_ordinary: bool, unchanged: bool) -> bool {
    previous_ordinary && !current_ordinary && unchanged
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (distinct && local && matches_target)
))]
fn valid_pair(distinct: bool, local: bool, matches_target: bool) -> bool {
    distinct && local && matches_target
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (claim && result_gid && closed)
))]
fn valid_evidence(claim: bool, result_gid: bool, closed: bool) -> bool {
    claim && result_gid && closed
}

#[cfg_attr(verus_keep_ghost, verus_spec(load => ensures load == (!frozen && parsed)))]
fn needs_report(frozen: bool, parsed: bool) -> bool {
    !frozen && parsed
}

#[cfg(not(verus_keep_ghost))]
pub use runtime::{check_header, first_freeze, refutation, scope_references};

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq))]
enum Reachability {
    Reached,
    Unknown,
    Unreachable,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures match result {
    Reachability::Reached => reached,
    Reachability::Unknown => !reached && missing,
    Reachability::Unreachable => !reached && !missing,
}))]
fn reachability(reached: bool, missing: bool) -> Reachability {
    if reached {
        Reachability::Reached
    } else if missing {
        Reachability::Unknown
    } else {
        Reachability::Unreachable
    }
}

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use crate::gid::declaration_gid;
    use crate::header::{header, Error};
    use serde::Deserialize;
    use std::collections::HashMap;

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Batch {
        modules: Vec<FirstFreeze>,
        graph: Vec<Node>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct FirstFreeze {
        target: String,
        inputs: Inputs,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Node {
        path: String,
        module: String,
        imports: Option<Vec<String>>,
    }

    fn consumer_path(source: &str, target: &str, graph: &[Node]) -> Result<Option<String>, String> {
        let by_path: HashMap<_, _> = graph.iter().map(|n| (n.path.as_str(), n)).collect();
        let names: HashMap<_, _> = graph
            .iter()
            .map(|n| (n.module.as_str(), n.path.as_str()))
            .collect();
        if graph.len() != by_path.len() || graph.len() != names.len() {
            return Err("duplicate managed Lean module".into());
        }
        let mut pending = vec![source];
        let mut visited = std::collections::HashSet::new();
        let mut missing: Option<&str> = None;
        let mut reached = false;
        while let Some(path) = pending.pop() {
            if !visited.insert(path) {
                continue;
            }
            let Some(imports) = by_path.get(path).and_then(|node| node.imports.as_ref()) else {
                if missing.is_none_or(|prior| path.encode_utf16().cmp(prior.encode_utf16()).is_lt())
                {
                    missing = Some(path);
                }
                continue;
            };
            if path == target {
                reached = true;
                break;
            }
            pending.extend(
                imports
                    .iter()
                    .filter_map(|name| names.get(name.as_str()).copied()),
            );
        }
        Ok(match super::reachability(reached, missing.is_some()) {
            super::Reachability::Reached => None,
            super::Reachability::Unknown => Some(format!(
                "UTILITY-INPUT-UNKNOWN module={target} reason=consumer-path-input-missing:{}",
                missing.unwrap()
            )),
            super::Reachability::Unreachable => Some(format!(
                "UTILITY-CONSUMER-UNREACHABLE module={target} consumer_module={source}"
            )),
        })
    }

    impl FirstFreeze {
        fn check(&self, graph: &[Node]) -> Result<Option<String>, String> {
            let path = &self.target;
            // SL-031 emits the protected classification finding separately.
            if self.inputs.frozen
                || self.inputs.previous.is_some()
                || !path.starts_with("D5/")
                || !path.ends_with(".lean")
            {
                return Err("invalid first-freeze scope".into());
            }
            let source = self.inputs.current.as_deref().ok_or("missing source")?;
            match classify(path, source, &self.inputs) {
                Err(Error::Invalid(reason)) => return Err(reason),
                Err(Error::Rejected(message)) => {
                    let (code, details) = message.split_once(' ').ok_or("missing failure code")?;
                    let code = code
                        .strip_prefix("DEPOSIT_HEADER_")
                        .ok_or("unknown failure code")?
                        .replace('_', "-");
                    return Ok(Some(format!("{code} {details}")));
                }
                Ok(()) => {}
            }
            let utility = utility_and_body(source)
                .and_then(|(text, _)| parse(text))
                .ok_or("invalid accepted utility")?;
            if utility.basis != "consumer" {
                return Ok(None);
            }
            let (module, _) = utility
                .target
                .rsplit_once('.')
                .ok_or("missing consumer selector")?;
            consumer_path(&format!("{module}.lean"), path, graph)
        }
    }

    pub fn first_freeze() -> Result<(), String> {
        let batch: Batch =
            serde_json::from_reader(std::io::stdin().lock()).map_err(|e| e.to_string())?;
        let mut replies = Vec::with_capacity(batch.modules.len());
        for request in batch.modules {
            let finding = request.check(&batch.graph)?;
            replies.push(serde_json::json!({"target":request.target,"finding":finding}));
        }
        serde_json::to_writer(std::io::stdout().lock(), &replies).map_err(|e| e.to_string())
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Inputs {
        frozen: bool,
        current: Option<String>,
        previous: Option<String>,
        tasks: Vec<Task>,
        report: Option<Vec<Module>>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Task {
        path: String,
        code: String,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Module {
        path: String,
        error: bool,
        declarations: Vec<Declaration>,
        refutation: Option<Evidence>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Declaration {
        name: String,
        included: bool,
        kind: String,
        axioms: Vec<String>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Evidence {
        claim: String,
        result: String,
        closed: bool,
    }

    #[derive(Default)]
    struct Utility<'a> {
        kind: &'a str,
        basis: &'a str,
        target: &'a str,
        external: Option<&'a str>,
        instance: Option<&'a str>,
        premises: Vec<&'a str>,
        result: Option<&'a str>,
        claim: Option<&'a str>,
    }

    impl<'a> Utility<'a> {
        fn ordinary(&self) -> bool {
            matches!(self.kind, "bounded-enumeration" | "certified-instance")
        }

        fn references(&self) -> impl Iterator<Item = &'a str> + '_ {
            (self.external.is_none() && !self.target.is_empty())
                .then_some(self.target)
                .into_iter()
                .chain(self.instance)
                .chain(self.premises.iter().copied())
                .chain(self.result)
                .chain(self.claim)
        }
    }

    fn parse(text: &str) -> Option<Utility<'_>> {
        if text == "none" {
            return Some(Utility {
                kind: "none",
                ..Utility::default()
            });
        }
        let mut fields = text.split("; ");
        let kind = fields.next()?.strip_prefix("kind=")?;
        if !matches!(
            kind,
            "certified-instance" | "bounded-enumeration" | "checker" | "numeric-reduction"
        ) {
            return None;
        }
        let (basis, target) = fields.next()?.strip_prefix("basis=")?.split_once('=')?;
        let (external, target) = match basis {
            "consumer" if declaration_gid(target) => (None, target),
            "refutes" | "terminal" => match target.split_once(':')? {
                ("gid", gid) if declaration_gid(gid) => (None, gid),
                ("atom", id)
                    if id.len() == 64
                        && id
                            .bytes()
                            .all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c)) =>
                {
                    (Some("atom"), id)
                }
                ("task", task)
                    if task.len() == 8
                        && task.starts_with("D5-T")
                        && task[4..].bytes().all(|c| c.is_ascii_digit()) =>
                {
                    (Some("task"), task)
                }
                _ => return None,
            },
            _ => return None,
        };
        let mut result = Utility {
            kind,
            basis,
            target,
            external,
            ..Utility::default()
        };
        let mut order = ["instance", "premises", "result", "claim"].into_iter();
        for field in fields {
            let (key, value) = field.split_once('=')?;
            order.find(|name| *name == key)?;
            match key {
                "premises" => {
                    for item in value.split(',') {
                        if !declaration_gid(item) {
                            return None;
                        }
                        result.premises.push(item);
                    }
                }
                "instance" if declaration_gid(value) => result.instance = Some(value),
                "result" if declaration_gid(value) => result.result = Some(value),
                "claim" if declaration_gid(value) => result.claim = Some(value),
                _ => return None,
            }
        }
        Some(result)
    }

    fn utility_and_body(source: &str) -> Option<(&str, &str)> {
        let lines: Vec<_> = source.split('\n').take(7).map(str::to_owned).collect();
        header(&lines)?;
        let rest = source.splitn(6, '\n').nth(5)?;
        let (line, digest) = rest.split_once('\n')?;
        let utility = line.strip_prefix("   utility: ")?;
        // The original grammar greedily consumes the last closer on its digest
        // line and at most one newline. Body comparison is byte exact.
        let end = digest.split('\n').next()?.rfind(" -/")? + 3;
        let body = &digest[end..];
        Some((utility, body.strip_prefix('\n').unwrap_or(body)))
    }

    pub fn refutation(source: &str) -> Option<(&str, &str)> {
        let (line, _) = utility_and_body(source)?;
        let utility = parse(line)?;
        (utility.basis == "refutes").then_some((utility.claim?, utility.result?))
    }

    pub fn scope_references(source: &str, root: bool) -> Vec<String> {
        let Some(utility) = utility_and_body(source).and_then(|(line, _)| parse(line)) else {
            return vec![];
        };
        let names: Vec<_> = if root {
            utility.references().collect()
        } else if utility.basis == "refutes" && utility.result.is_some() {
            utility.claim.into_iter().collect()
        } else {
            vec![]
        };
        names
            .into_iter()
            .map(|gid| {
                let (module, _) = gid.rsplit_once('.').expect("parsed declaration GID");
                format!("{module}.lean")
            })
            .collect()
    }

    fn resolve<'a>(module: &'a Module, selector: &str) -> Option<&'a Declaration> {
        let mut matches = module
            .declarations
            .iter()
            .filter(|item| item.included && item.name.rsplit('.').next() == Some(selector));
        let first = matches.next()?;
        matches.next().is_none().then_some(first)
    }

    fn standard(item: &Declaration) -> bool {
        item.axioms
            .iter()
            .all(|a| matches!(a.as_str(), "propext" | "Classical.choice" | "Quot.sound"))
    }

    fn task_codes(text: &str) -> impl Iterator<Item = String> + '_ {
        text.match_indices("TASK D5-T")
            .filter_map(move |(start, prefix)| {
                let digits = text.get(start + prefix.len()..)?.get(..4)?;
                digits
                    .bytes()
                    .all(|b| b.is_ascii_digit())
                    .then(|| format!("D5-T{digits}"))
            })
    }

    pub fn check_header(
        path: &str,
        source: &str,
        frozen: bool,
        previous: Option<String>,
        sources: &std::collections::BTreeMap<String, String>,
        report_path: &std::path::Path,
    ) -> Result<(), Error> {
        let parsed = utility_and_body(source).and_then(|(line, _)| parse(line));
        let mut tasks = Vec::new();
        let report = if super::needs_report(frozen, parsed.is_some()) {
            parsed
        } else {
            None
        }
        .and_then(|utility| {
            let report = crate::native::header_report(report_path, path, sources).ok()?;
            if utility.external == Some("task") {
                for (owner, text) in sources
                    .iter()
                    .filter(|(p, _)| p.starts_with("D5/") && p.ends_with(".lean"))
                {
                    tasks.extend(task_codes(text).map(|code| Task {
                        path: owner.clone(),
                        code,
                    }));
                }
            }
            let referenced = scope_references(source, true);
            Some(
                report
                    .modules
                    .into_iter()
                    .filter(|m| m.source_path == path || referenced.contains(&m.source_path))
                    .map(|m| Module {
                        path: m.source_path,
                        error: false,
                        declarations: m
                            .declarations
                            .into_iter()
                            .map(|d| Declaration {
                                name: d.name,
                                kind: d.kind,
                                included: d.include_in_statement,
                                axioms: d.axioms,
                            })
                            .collect(),
                        refutation: m.utility_refutation.map(|e| Evidence {
                            claim: e.claim_gid,
                            result: e.result_gid,
                            closed: e.is_closed_negation,
                        }),
                    })
                    .collect(),
            )
        });
        validate(
            path,
            source,
            &Inputs {
                frozen,
                current: (!frozen).then(|| source.to_owned()),
                previous,
                tasks,
                report,
            },
        )
    }

    pub fn validate(path: &str, source: &str, inputs: &Inputs) -> Result<(), Error> {
        if inputs.frozen {
            if inputs.current.is_some()
                || inputs.report.is_some()
                || !inputs.tasks.is_empty()
                || inputs.previous.is_some()
            {
                return Err(Error::Invalid(format!(
                    "inconsistent protected inputs: {path}"
                )));
            }
            return Ok(());
        }
        if inputs.current.as_deref() != Some(source) {
            return Err(Error::Invalid(format!(
                "inconsistent utility source: {path}"
            )));
        }
        classify(path, source, inputs)
    }

    fn classify(path: &str, source: &str, inputs: &Inputs) -> Result<(), Error> {
        let failure = |code: &str, detail: &str| {
            let separator = if detail.is_empty() { "" } else { " " };
            Error::Rejected(format!(
                "DEPOSIT_HEADER_UTILITY_{code} module={path}{separator}{detail}"
            ))
        };
        let (text, body) = utility_and_body(source)
            .filter(|(text, _)| *text != "EDIT-ME")
            .ok_or_else(|| failure("MISSING", ""))?;
        let u = parse(text).ok_or_else(|| failure("SYNTAX", ""))?;
        let report = inputs
            .report
            .as_ref()
            .ok_or_else(|| failure("INPUT_UNKNOWN", "reason=current-lean-report-load-failed"))?;
        let modules: HashMap<_, _> = report.iter().map(|row| (row.path.as_str(), row)).collect();
        if modules.len() != report.len() {
            return Err(Error::Invalid(format!(
                "duplicate utility report modules: {path}"
            )));
        }
        let current = modules
            .get(path)
            .filter(|m| !m.error)
            .ok_or_else(|| failure("INPUT_UNKNOWN", "reason=current-lean-report-missing"))?;
        let refutes = u.basis == "refutes";
        if super::ordinary_banned(u.ordinary(), refutes) {
            return Err(failure(
                "ORDINARY_INSTANCE_BANNED",
                "reason=ordinary-positive-instances-require-refutation",
            ));
        }
        if !refutes {
            match u.kind {
                "checker" if u.instance.is_none() => return Err(failure("INSTANCE_MISSING", "")),
                "numeric-reduction" if u.premises.is_empty() => {
                    return Err(failure("PREMISES_MISSING", ""))
                }
                "numeric-reduction" if u.basis != "consumer" => {
                    return Err(failure(
                        "SYNTAX",
                        "reason=numeric-reduction-requires-consumer-or-refutes",
                    ))
                }
                _ => {}
            }
        }
        let mut declarations = HashMap::new();
        for gid in u.references() {
            let (module, selector) = gid.rsplit_once('.').expect("parsed declaration GID");
            let file = format!("{module}.lean");
            let row = modules
                .get(file.as_str())
                .filter(|m| !m.error)
                .ok_or_else(|| {
                    failure(
                        "INPUT_UNKNOWN",
                        &format!("target_module={file} reason=current-lean-report-missing"),
                    )
                })?;
            let declaration = resolve(row, selector)
                .ok_or_else(|| failure("TARGET_DANGLING", &format!("target={gid}")))?;
            declarations.insert(gid, declaration);
        }
        if u.external == Some("atom") {
            return Err(failure(
                "TARGET_DANGLING",
                &format!(
                    "target=atom:{} reason=use-a-local-task-or-declaration",
                    u.target
                ),
            ));
        }
        if u.external == Some("task") {
            let mut owners = HashMap::new();
            for item in &inputs.tasks {
                if owners
                    .insert(&item.code, &item.path)
                    .is_some_and(|old| old != &item.path)
                {
                    return Err(failure("INPUT_UNKNOWN", "reason=ambiguous-task-owner"));
                }
            }
            if !owners.keys().any(|key| key.as_str() == u.target) {
                return Err(failure(
                    "TARGET_DANGLING",
                    &format!("target=task:{}", u.target),
                ));
            }
        }
        if refutes {
            let (Some(claim), Some(result)) = (u.claim, u.result) else {
                return Err(failure(
                    "REFUTATION_INVALID",
                    "reason=claim-and-result-required",
                ));
            };
            if !super::valid_pair(
                claim != result,
                result.rsplit_once('.').map(|(p, _)| p) == path.strip_suffix(".lean"),
                u.external.is_some() || u.target == claim,
            ) {
                return Err(failure(
                    "REFUTATION_INVALID",
                    "reason=claim-result-target-mismatch",
                ));
            }
            let theorem = declarations[result];
            let definition = declarations[claim];
            if theorem.kind != "theorem"
                || definition.kind != "def"
                || !standard(theorem)
                || !standard(definition)
            {
                return Err(failure(
                    "REFUTATION_INVALID",
                    "reason=invalid-result-or-claim-declaration",
                ));
            }
            let evidence = current.refutation.as_ref().ok_or_else(|| {
                failure(
                    "REFUTATION_EVIDENCE_MISSING",
                    "reason=current-typed-refutation-evidence-required",
                )
            })?;
            if !super::valid_evidence(
                evidence.claim == claim,
                evidence.result == result,
                evidence.closed,
            ) {
                return Err(failure(
                    "REFUTATION_INVALID",
                    "reason=not-a-closed-proof-of-not-claim",
                ));
            }
        }
        if let Some((old, old_body)) = inputs.previous.as_deref().and_then(utility_and_body) {
            if super::downgrade(
                parse(old).is_some_and(|v| v.ordinary()),
                u.ordinary(),
                body == old_body,
            ) {
                return Err(failure(
                    "CLASSIFICATION_DOWNGRADE",
                    "reason=ordinary-body-unchanged",
                ));
            }
        }
        Ok(())
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;

        const MODULE: &str = "D5/S0/Carrier/Probe.lean";
        const CLAIM: &str = "D5/S0/Carrier/Probe.claim";
        const RESULT: &str = "D5/S0/Carrier/Probe.result";

        fn source(utility: &str) -> String {
            format!("/- GID: D5/S0/Carrier/Probe\n   generality: G\n   mirror-B: B\n   mirror-E: E\n   anchors: []\n   utility: {utility}\n   digest: x -/\nbody\n")
        }

        fn inputs() -> Inputs {
            serde_json::from_value(json!({
                "frozen":false, "previous":null,"tasks":[],
                "report":[{
                    "path":MODULE,"error":false,
                    "declarations":[
                        {"name":"ns.claim","kind":"def","included":true,"axioms":[]},
                        {"name":"ns.result","kind":"theorem","included":true,"axioms":["Quot.sound"]}],
                    "refutation":{"claim":CLAIM,"result":RESULT,"closed":true}
                }]
            })).unwrap()
        }

        #[test]
        fn first_freeze_reaches_imports_through_cycles_and_reports_missing_in_order() {
            let node = |name: &str, imports: Option<&[&str]>| Node {
                path: format!("{name}.lean"),
                module: name.into(),
                imports: imports.map(|items| items.iter().map(|s| s.to_string()).collect()),
            };
            let mut graph = vec![
                node(
                    "Consumer",
                    Some(&["MissingB", "Cycle", "MissingA", "External", "Cycle"]),
                ),
                node("Cycle", Some(&["Consumer", "Target"])),
                node("Target", Some(&[])),
                node("MissingB", None),
                node("MissingA", None),
            ];
            let check = |nodes: &[Node]| consumer_path("Consumer.lean", "Target.lean", nodes);
            assert_eq!(check(&graph), Ok(None));
            graph[1].imports = Some(vec!["Consumer".into()]);
            assert_eq!(check(&graph),Ok(Some("UTILITY-INPUT-UNKNOWN module=Target.lean reason=consumer-path-input-missing:MissingA.lean".into())));
            graph.truncate(3);
            assert_eq!(
                check(&graph),
                Ok(Some(
                    "UTILITY-CONSUMER-UNREACHABLE module=Target.lean consumer_module=Consumer.lean"
                        .into()
                ))
            );
            graph.push(node("Cycle", None));
            assert!(check(&graph).is_err());
        }

        #[test]
        fn first_freeze_adds_consumer_path_after_utility_and_keeps_sl031_codes() {
            let mut request = FirstFreeze {
                target: MODULE.into(),
                inputs: inputs(),
            };
            request.inputs.current = Some(source("EDIT-ME"));
            assert_eq!(
                request.check(&[]),
                Ok(Some(format!("UTILITY-MISSING module={MODULE}")))
            );
            request.inputs.current = Some(source(&format!(
                "kind=checker; basis=consumer={CLAIM}; instance={RESULT}"
            )));
            assert_eq!(request.check(&[]),Ok(Some(format!("UTILITY-INPUT-UNKNOWN module={MODULE} reason=consumer-path-input-missing:{MODULE}"))));
            assert_eq!(
                request.check(&[Node {
                    path: MODULE.into(),
                    module: "D5.S0.Carrier.Probe".into(),
                    imports: Some(vec![])
                }]),
                Ok(None)
            );
            request.inputs.frozen = true;
            assert!(request.check(&[]).is_err());
        }

        fn denied(text: &str, inputs: &Inputs, code: &str, reason: &str) {
            let err = classify(MODULE, &source(text), inputs).unwrap_err();
            let expected = format!("DEPOSIT_HEADER_UTILITY_{code} module={MODULE} {reason}");
            assert_eq!(err, Error::Rejected(expected.trim_end().to_owned()));
        }

        #[test]
        fn task_codes_are_four_ascii_digits_from_the_formal_text() {
            let codes = task_codes("TASK D5-T0001x TASK D5-T123 TASK D5-Tabcd TASK D5-T11111")
                .collect::<Vec<_>>();
            assert_eq!(codes, ["D5-T0001", "D5-T1111"]);
        }

        #[test]
        fn frozen_skips_report_and_first_freeze_preserves_failure_order() {
            let mut i = inputs();
            i.report = None;
            denied("EDIT-ME", &i, "MISSING", "");
            denied("", &i, "SYNTAX", "");
            denied(
                "none",
                &i,
                "INPUT_UNKNOWN",
                "reason=current-lean-report-load-failed",
            );
            i.frozen = true;
            assert_eq!(validate(MODULE, "no utility", &i), Ok(()));
            i.previous = Some(String::new());
            assert!(matches!(
                validate(MODULE, "no utility", &i),
                Err(Error::Invalid(_))
            ));
            i = inputs();
            i.report.as_mut().unwrap().clear();
            denied(
                "none",
                &i,
                "INPUT_UNKNOWN",
                "reason=current-lean-report-missing",
            );
        }

        #[test]
        fn field_order_target_types_and_ordinary_cases() {
            let i = inputs();
            let checker = format!("kind=checker; basis=terminal=gid:{CLAIM}");
            denied(&checker, &i, "INSTANCE_MISSING", "");
            let full = format!("{checker}; instance={RESULT}");
            assert_eq!(classify(MODULE, &source(&full), &i), Ok(()));
            for malformed in [
                format!("{full}; instance={RESULT}"),
                format!("{checker}; result={RESULT}; premises={CLAIM}"),
                full.replace("; ", ";"),
                full.replace(CLAIM, "D5/S0/Carrier/Probe"),
                full.replace(RESULT, "D5/B/S0/Carrier/Probe"),
                full.replace(CLAIM, "D5/S0/Carrier/Probe._3.xy"),
            ] {
                denied(&malformed, &i, "SYNTAX", "");
            }
            for kind in ["bounded-enumeration", "certified-instance"] {
                denied(
                    &checker.replace("checker", kind),
                    &i,
                    "ORDINARY_INSTANCE_BANNED",
                    "reason=ordinary-positive-instances-require-refutation",
                );
            }
            let numeric = checker.replace("checker", "numeric-reduction");
            denied(&numeric, &i, "PREMISES_MISSING", "");
            denied(
                &format!("{numeric}; premises={CLAIM}"),
                &i,
                "SYNTAX",
                "reason=numeric-reduction-requires-consumer-or-refutes",
            );
            let valid = format!(
                "kind=numeric-reduction; basis=consumer={CLAIM}; premises={RESULT},{CLAIM}"
            );
            assert_eq!(classify(MODULE, &source(&valid), &i), Ok(()));
        }

        #[test]
        fn ambiguous_references_tasks_and_atom_fail_closed() {
            let mut i = inputs();
            let checker = format!("kind=checker; basis=terminal=task:D5-T0032; instance={RESULT}");
            denied(&checker, &i, "TARGET_DANGLING", "target=task:D5-T0032");
            i.tasks.push(Task {
                path: MODULE.into(),
                code: "D5-T0032".into(),
            });
            assert_eq!(classify(MODULE, &source(&checker), &i), Ok(()));
            i.tasks.push(Task {
                path: "D5/S0/Carrier/Other.lean".into(),
                code: "D5-T0032".into(),
            });
            denied(&checker, &i, "INPUT_UNKNOWN", "reason=ambiguous-task-owner");
            let atom = "a".repeat(64);
            denied(
                &checker.replace("task:D5-T0032", &format!("atom:{atom}")),
                &i,
                "TARGET_DANGLING",
                &format!("target=atom:{atom} reason=use-a-local-task-or-declaration"),
            );
            denied(
                &checker.replace(RESULT, "D5/S0/Carrier/Other.result"),
                &i,
                "INPUT_UNKNOWN",
                "target_module=D5/S0/Carrier/Other.lean reason=current-lean-report-missing",
            );
            i.report.as_mut().unwrap()[0]
                .declarations
                .push(Declaration {
                    name: "duplicate.result".into(),
                    kind: "def".into(),
                    included: true,
                    axioms: vec![],
                });
            denied(&checker, &i, "TARGET_DANGLING", &format!("target={RESULT}"));
        }

        #[test]
        fn scope_uses_all_root_references_but_only_paired_transitive_claims() {
            let start = format!("kind=certified-instance; basis=refutes=gid:{CLAIM}");
            let claim = "D5/S0/Carrier/Other.value";
            let text = source(&format!("{start}; result={RESULT}; claim={claim}"));
            assert_eq!(
                scope_references(&text, true),
                [MODULE, MODULE, "D5/S0/Carrier/Other.lean"]
            );
            assert_eq!(scope_references(&text, false), ["D5/S0/Carrier/Other.lean"]);
            assert!(
                scope_references(&source(&format!("{start}; claim={claim}")), false).is_empty()
            );
            assert!(scope_references(&source("none"), true).is_empty());
        }

        #[test]
        fn closed_refutation_requires_exact_pair_and_standard_axioms() {
            let mut i = inputs();
            let start = format!("kind=certified-instance; basis=refutes=gid:{CLAIM}");
            denied(
                &start,
                &i,
                "REFUTATION_INVALID",
                "reason=claim-and-result-required",
            );
            let text = format!("{start}; result={RESULT}; claim={CLAIM}");
            assert_eq!(classify(MODULE, &source(&text), &i), Ok(()));
            denied(
                &text.replace(RESULT, CLAIM),
                &i,
                "REFUTATION_INVALID",
                "reason=claim-result-target-mismatch",
            );
            i.report.as_mut().unwrap()[0]
                .refutation
                .as_mut()
                .unwrap()
                .closed = false;
            denied(
                &text,
                &i,
                "REFUTATION_INVALID",
                "reason=not-a-closed-proof-of-not-claim",
            );
            i.report.as_mut().unwrap()[0].refutation = None;
            denied(
                &text,
                &i,
                "REFUTATION_EVIDENCE_MISSING",
                "reason=current-typed-refutation-evidence-required",
            );
            i.report.as_mut().unwrap()[0].declarations[0]
                .axioms
                .push("sorryAx".into());
            denied(
                &text,
                &i,
                "REFUTATION_INVALID",
                "reason=invalid-result-or-claim-declaration",
            );
        }

        #[test]
        fn downgrade_uses_byte_exact_body_after_last_header_closer() {
            let mut i = inputs();
            let previous = source(&format!(
                "kind=bounded-enumeration; basis=terminal=gid:{CLAIM}"
            ));
            i.previous = Some(previous.replace("x -/", "x -/ more -/"));
            denied(
                "none",
                &i,
                "CLASSIFICATION_DOWNGRADE",
                "reason=ordinary-body-unchanged",
            );
            i.previous = Some(previous.replace("body\n", "body \n"));
            assert_eq!(classify(MODULE, &source("none"), &i), Ok(()));
            i.previous = Some(previous.replace("   digest:", "   broken:"));
            assert_eq!(classify(MODULE, &source("none"), &i), Ok(()));
        }
    }
}
