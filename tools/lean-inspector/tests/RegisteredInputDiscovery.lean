import LeanInformationAudit.Contract.InputDiscovery
#check main

open Lean

#eval IO.FS.withTempDir fun directory => do
  initSearchPath (← findSysroot)
  let moduleName := `LeanInformationAudit.Contract.InputDiscovery
  let object ← findOLean moduleName
  let result := directory / "projection.json"
  unless (← main [moduleName.toString, object.toString, result.toString]) == 0 do
    throw <| IO.userError "input discovery could not inspect its own compiled module"
  let projection ← IO.ofExcept (Json.parse (← IO.FS.readFile result))
  unless projection == Json.mkObj [
    ("schema", toJson "stratalint-judge-input-projection-v1"),
    ("module", toJson moduleName.toString), ("inputs", Json.arr #[])] do
    throw <| IO.userError "unexpected projection for the compiled input-discovery executable"
  let missing := directory / "absent.olean"
  let unpublished := directory / "unpublished.json"
  unless (← main [moduleName.toString, missing.toString, unpublished.toString]) == 1 && !(← unpublished.pathExists) do
    throw <| IO.userError "input discovery published a projection for a missing object"
