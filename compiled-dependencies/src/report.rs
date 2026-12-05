#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Only a public value declaration in another module can contribute an external user.
#[cfg_attr(verus_keep_ghost, verus_spec(include => ensures
    include == (!same_module && !private && !internal && value_declaration)))]
fn external_user(
    same_module: bool,
    private: bool,
    internal: bool,
    value_declaration: bool,
) -> bool {
    !same_module && !private && !internal && value_declaration
}

#[cfg(not(verus_keep_ghost))]
use crate::admission::exact_count;
#[cfg(not(verus_keep_ghost))]
use crate::graph::{Adjacency, Relations};
#[cfg(not(verus_keep_ghost))]
use crate::request::Request;
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::collections::{BTreeMap, BTreeSet};

#[cfg(not(verus_keep_ghost))]
#[derive(Default, Deserialize)]
pub struct Raw {
    modules: Vec<Module>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Module {
    module: String,
    status: String,
    detail: Option<String>,
    imports: Vec<String>,
    declarations: Vec<Declaration>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, serde::Serialize)]
struct Declaration {
    name: String,
    module: String,
    user_name: String,
    kind: String,
    private: bool,
    internal: bool,
    #[serde(rename = "type")]
    types: Vec<String>,
    value: Option<Vec<String>>,
}

#[cfg(not(verus_keep_ghost))]
fn body_kind(kind: &str) -> bool {
    matches!(kind, "theorem" | "definition" | "opaque")
}

#[cfg(not(verus_keep_ghost))]
pub fn summarize(raw: Raw, query: &Request, acquisition: Value) -> Value {
    let mut gaps = Vec::new();
    let mut gap = |code: &str, subject: &str| gaps.push(json!({"code":code,"subject":subject}));
    if !query.domain.complete {
        gap(
            "USER_DOMAIN_INCOMPLETE",
            "caller did not declare the module list complete",
        );
    }
    let acquired = acquisition["complete"] == true;
    if !acquired {
        gap(
            "ACQUISITION_INCOMPLETE",
            acquisition["status"]
                .as_str()
                .unwrap_or("runtime_unavailable"),
        );
    }
    let mut modules = BTreeMap::new();
    for item in &raw.modules {
        if modules.insert(item.module.as_str(), item).is_some() {
            gap("DUPLICATE_MODULE", &item.module);
        }
    }
    let mut rows = BTreeMap::new();
    let mut imports = Adjacency::new();
    for name in &query.domain.modules {
        let observed = modules.get(name.as_str());
        imports.insert(
            name.clone(),
            observed.map(|m| m.imports.clone()).unwrap_or_default(),
        );
        let Some(module) = observed.filter(|m| m.status == "ok") else {
            gap("MISSING_MODULE", name);
            continue;
        };
        for row in &module.declarations {
            if row.module != *name {
                gap("DECLARATION_OWNER_MISMATCH", &row.name);
                continue;
            }
            if rows.insert(row.name.as_str(), row).is_some() {
                gap("DUPLICATE_DECLARATION", &row.name);
            }
            if row.value.is_none() && body_kind(&row.kind) {
                gap("MISSING_REQUIRED_VALUE", &row.name);
            }
        }
    }
    for target in &query.targets {
        if !rows.contains_key(target.as_str()) {
            gap("UNKNOWN_DECLARATION", target);
        }
    }
    let complete = exact_count(query.domain.complete, acquired, gaps.len(), 0).is_some();
    let imports = Relations::new(imports);
    let types = Relations::new(
        rows.values()
            .map(|r| (r.name.clone(), r.types.clone()))
            .collect(),
    );
    let values = Relations::new(
        rows.values()
            .map(|r| (r.name.clone(), r.value.clone().unwrap_or_default()))
            .collect(),
    );
    let names = rows.keys().copied().collect();
    let boundary: BTreeSet<_> = types
        .boundary(&names)
        .chain(values.boundary(&names))
        .collect();
    let declarations: Vec<_> = rows
        .values()
        .map(|r| {
            let mut row = json!(r);
            for (key, graph, observed) in [
                ("type", &types, true),
                ("value", &values, r.value.is_some()),
            ] {
                let mut edges = graph.report(&r.name);
                edges["complete"] = json!(complete);
                edges["status"] = json!(if observed { "observed" } else { "no_value" });
                if !observed {
                    edges["forward"] = Value::Null;
                }
                row[key] = edges;
            }
            row
        })
        .collect();
    let mut queries = Vec::new();
    for target in &query.targets {
        let mut paths = BTreeMap::new();
        if let Some(target_row) = rows.get(target.as_str()) {
            for row in rows.values().filter(|r| {
                external_user(
                    r.module == target_row.module,
                    r.private,
                    r.internal,
                    body_kind(&r.kind),
                )
            }) {
                if let Some(path) = values.path(&row.name, target) {
                    paths.insert(&row.name, path);
                }
            }
        }
        queries.push(json!({"target":target,"status":if complete {"complete"} else {"incomplete"},
            "external_value_users":paths.keys().collect::<Vec<_>>(),
            "external_value_user_count":exact_count(query.domain.complete, acquired, gaps.len(), paths.len()),
            "value_paths":paths}));
    }
    let module_rows: Vec<_> = query.domain.modules.iter().collect::<BTreeSet<_>>().into_iter().map(|name| {
        let record = modules.get(name.as_str());
        json!({"module":name,"status":record.map(|m| m.status.as_str()).unwrap_or("missing"),
            "detail":record.and_then(|m| m.detail.as_ref()), "complete":complete, "imports":imports.report(name)})
    }).collect();
    json!({"schema":"compiled-dependencies-v1","revision":query.revision,"domain":query.domain,
        "complete":complete,"gaps":gaps,"acquisition":acquisition,"boundary_constants":boundary,
        "declarations":declarations,"modules":module_rows,"queries":queries,
        "path_scope":"intermediate declarations in domain modules only","semantics":{
            "direct":"one raw constant occurrence edge; imports are separate module edges",
            "transitive":"positive-length paths of the same edge kind, excluding self",
            "reverse":"sources in domain that reach this declaration or module",
            "type":"compiled type constants plus constructors for inductives",
            "value":"raw proof or definition expression constants, without reduction or dead-term removal",
            "external_users":"public non-internal theorem/definition/opaque declarations in other domain modules; private and generated intermediates remain in paths",
            "boundary":"out-of-domain constants are unexpanded terminals; no whole-repository claim",
            "not_a_judge":"not live-path, irreplaceability, escape-witness, research-value or admission evidence"}})
}

#[cfg(test)]
mod tests {
    use super::*;
    fn row(name: &str, module: &str, types: &[&str], values: &[&str], private: bool) -> Value {
        json!({"name":name,"user_name":name,"module":module,"kind":"theorem",
               "private":private,"internal":false,"type":types,"value":values})
    }
    fn snapshot() -> Value {
        json!({"modules":[
            {"module":"A","status":"ok","imports":[],"declarations":[row("seed","A",&[],&[],false)]},
            {"module":"B","status":"ok","imports":["A"],"declarations":[
                row("helper","B",&[],&["seed"],true),
                row("user","B",&[],&["helper","outside"],false),
                row("typeOnly","B",&["seed"],&[],false)]}
        ]})
    }
    fn report(raw: Value, complete: bool, acquired: bool) -> Value {
        let query = Request::parse(json!({"revision":"a".repeat(40),
            "domain":{"complete":complete,"modules":["A","B"]},"targets":["seed"]}))
        .unwrap();
        summarize(
            serde_json::from_value(raw).unwrap(),
            &query,
            json!({"complete":acquired,"status":if acquired {"built"} else {"freshness_unverified"}}),
        )
    }
    #[test]
    fn finite_domain_distinguishes_imports_types_values_and_private_intermediates() {
        let mut raw = snapshot();
        raw["modules"][0]["declarations"][0]["value"] = json!(["user"]);
        let result = report(raw, true, true);
        let query = &result["queries"][0];
        assert_eq!(query["external_value_users"], json!(["user"]));
        assert_eq!(query["external_value_user_count"], 1);
        assert_eq!(
            query["value_paths"]["user"],
            json!(["user", "helper", "seed"])
        );
        assert_eq!(result["boundary_constants"], json!(["outside"]));
        assert_eq!(
            result["modules"][0]["imports"]["reverse"]["direct"],
            json!(["B"])
        );
        let seed = result["declarations"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["name"] == "seed")
            .unwrap();
        assert_eq!(seed["type"]["reverse"]["direct"], json!(["typeOnly"]));
        assert_eq!(
            seed["value"]["reverse"]["transitive"],
            json!(["helper", "user"])
        );
    }

    #[test]
    fn an_absent_constructor_value_and_an_observed_empty_value_have_distinct_edges() {
        let mut raw = snapshot();
        let mut carrier = row("Carrier", "A", &[], &[], false);
        carrier["kind"] = json!("inductive");
        carrier["value"] = Value::Null;
        raw["modules"][0]["declarations"]
            .as_array_mut()
            .unwrap()
            .push(carrier);

        let result = report(raw, true, true);
        assert_eq!(result["complete"], true);
        let declarations = result["declarations"].as_array().unwrap();
        let value = |name: &str| &declarations.iter().find(|r| r["name"] == name).unwrap()["value"];
        assert_eq!(value("Carrier")["status"], "no_value");
        assert!(value("Carrier")["forward"].is_null());
        assert_eq!(value("seed")["status"], "observed");
        assert_eq!(value("seed")["forward"]["direct"], json!([]));
    }

    #[test]
    fn generated_value_intermediates_keep_their_paths_and_outside_edges_end_the_search() {
        let mut raw = snapshot();
        let declarations = raw["modules"][1]["declarations"].as_array_mut().unwrap();
        let mut generated = row("user.match_1", "B", &[], &["helper"], false);
        generated["internal"] = json!(true);
        declarations.push(generated);
        declarations[1]["value"] = json!(["user.match_1"]);
        let result = report(raw.clone(), true, true);
        let query = &result["queries"][0];
        assert_eq!(query["external_value_users"], json!(["user"]));
        assert_eq!(
            query["value_paths"]["user"],
            json!(["user", "user.match_1", "helper", "seed"])
        );

        raw["modules"][1]["declarations"][1]["value"] = json!(["outside"]);
        let result = report(raw, true, true);
        assert_eq!(result["queries"][0]["external_value_user_count"], 0);
        assert_eq!(result["boundary_constants"], json!(["outside"]));
        assert_eq!(
            result["path_scope"],
            "intermediate declarations in domain modules only"
        );
    }

    #[test]
    fn incomplete_inputs_carry_observations_without_an_exact_count() {
        let mut missing = snapshot();
        missing["modules"][1]["declarations"][0]["value"] = Value::Null;
        let mut wrong_owner = snapshot();
        wrong_owner["modules"][1]["declarations"][0]["module"] = json!("A");
        let mut duplicate = snapshot();
        duplicate["modules"]
            .as_array_mut()
            .unwrap()
            .push(snapshot()["modules"][0].clone());
        let mut absent_module = snapshot();
        absent_module["modules"].as_array_mut().unwrap().pop();
        let mut unknown_target = snapshot();
        unknown_target["modules"][0]["declarations"]
            .as_array_mut()
            .unwrap()
            .clear();
        for (raw, domain, acquired, expected) in [
            (absent_module, true, true, "MISSING_MODULE"),
            (unknown_target, true, true, "UNKNOWN_DECLARATION"),
            (snapshot(), false, true, "USER_DOMAIN_INCOMPLETE"),
            (snapshot(), true, false, "ACQUISITION_INCOMPLETE"),
            (missing, true, true, "MISSING_REQUIRED_VALUE"),
            (wrong_owner, true, true, "DECLARATION_OWNER_MISMATCH"),
            (duplicate, true, true, "DUPLICATE_MODULE"),
        ] {
            let result = report(raw, domain, acquired);
            assert_eq!(result["complete"], false);
            assert_eq!(result["gaps"][0]["code"], expected);
            assert!(result["queries"][0]["external_value_user_count"].is_null());
        }
    }
}
