import Inspector
#check LeanInformationAudit.InspectorProducer.main

open Lean

#eval IO.FS.withTempDir fun directory => do
  let request := directory / "modules.json"
  let output := directory / "frozen.json"
  let owner := "LeanInformationAuditInterface.Contract.Core"
  IO.FS.writeFile request (toJson #[owner]).compress
  let args := ["--frozen-dependencies-v1", request.toString, output.toString]
  LeanInformationAudit.InspectorProducer.main args
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile output))
  let rows ← IO.ofExcept json.getArr?
  unless rows.size == 1 && (rows[0]!.getObjValAs? String "module").toOption == some owner do
    throw <| IO.userError "missing requested frozen module"
  let declarations ← IO.ofExcept (rows[0]!.getObjValAs? (Array Json) "declarations")
  unless declarations.any (fun row =>
      (row.getObjValAs? String "nameKey").toOption == some "ns(ns(ns(n0,20:LeanInformationAudit),8:Contract),3:Ref)" &&
      (row.getObjValAs? String "kind").toOption == some "inductive") do
    throw <| IO.userError "missing the Core Ref inductive"
  IO.FS.writeFile request (toJson #["MissingRegisteredInspectorModule"]).compress
  let rejected ← try
    LeanInformationAudit.InspectorProducer.main args
    pure false
  catch error =>
    pure (error.toString.contains "MissingRegisteredInspectorModule")
  unless rejected do throw <| IO.userError "unavailable frozen module was accepted"
