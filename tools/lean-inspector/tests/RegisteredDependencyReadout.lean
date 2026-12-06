import LeanInformationAudit.DependencyReadout
#check LeanInformationAudit.DependencyReadout.readModules

open Lean

#eval do
  initSearchPath (← findSysroot)
  let moduleName := `LeanInformationAudit.DependencyReadout
  let missingName := `MissingRegisteredReadoutModule
  let report ← LeanInformationAudit.DependencyReadout.readModules #[moduleName, missingName]
  let rows ← IO.ofExcept (report.getObjValAs? (Array Json) "modules")
  unless rows.size == 2 do throw <| IO.userError "unexpected dependency readout rows"
  let found := rows[0]!
  let missing := rows[1]!
  unless (found.getObjValAs? String "module").toOption == some moduleName.toString &&
      (found.getObjValAs? String "status").toOption == some "ok" do
    throw <| IO.userError "failed to read the compiled dependency reader"
  let declarations ← IO.ofExcept (found.getObjValAs? (Array Json) "declarations")
  unless declarations.any (fun row =>
      (row.getObjValAs? String "name").toOption == some "LeanInformationAudit.DependencyReadout.readModules" &&
      (row.getObjValAs? String "kind").toOption == some "definition") do
    throw <| IO.userError "missing the compiled readModules definition"
  unless (missing.getObjValAs? String "module").toOption == some missingName.toString &&
      (missing.getObjValAs? String "status").toOption == some "read_failed" &&
      (missing.getObjValAs? (Array Json) "declarations").toOption == some #[] &&
      (missing.getObjValAs? String "detail").toOption.any (fun (detail : String) => detail.contains "raw.missing_olean") do
    throw <| IO.userError "unexpected missing-module diagnostic"
