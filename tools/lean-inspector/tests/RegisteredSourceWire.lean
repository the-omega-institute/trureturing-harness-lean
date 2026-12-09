import Lean
import LeanInformationAuditRegTests.CompiledCyclicWire
import LeanInformationAuditRegTests.CompiledNamedClaimWire
import LeanInformationAuditRegTests.CompiledQuantumWire
import LeanInformationAuditRegTests.CompiledSourceWire
import LeanInformationAuditRegTests.CompiledTorusWire
import LeanInformationAuditRegTests.CyclicSourceInventory

open Lean LeanInformationAuditRegTests

/-- The managed source-family verifier reads the bytes between the raw string delimiters. -/
private def managedInput (moduleName compiled : String) : IO Json := do
  let source ← IO.FS.readFile ("tools/lean-inspector/LeanInformationAuditRegTests/" ++ moduleName ++ ".lean")
  let [_, suffix] := source.splitOn "r##\"" | throw <| IO.userError s!"missing raw literal in {moduleName}"
  let [payload, _] := suffix.splitOn "\"##" | throw <| IO.userError s!"unterminated raw literal in {moduleName}"
  unless payload.toUTF8 == compiled.toUTF8 do
    throw <| IO.userError s!"managed and compiled inputs differ for {moduleName}"
  IO.ofExcept (Json.parse compiled)

#eval do
  let cases : Array (String × String × Nat × Nat) := #[
    ("CompiledCyclicWire", CompiledCyclicWire.canonical, 5, 26),
    ("CompiledNamedClaimWire", CompiledNamedClaimWire.canonical, 4, 4),
    ("CompiledQuantumWire", CompiledQuantumWire.canonical, 1, 1),
    ("CompiledSourceWire", CompiledSourceWire.canonical, 3, 12),
    ("CompiledTorusWire", CompiledTorusWire.canonical, 1, 1)]
  for (name, compiled, moduleCount, recordCount) in cases do
    let modules ← IO.ofExcept ((← managedInput name compiled).getArr?)
    unless modules.size == moduleCount do throw <| IO.userError s!"wrong module count in {name}"
    let mut count := 0
    for row in modules do
      let records ← IO.ofExcept (row.getObjValAs? (Array Json) "records")
      for item in records do
        let key ← IO.ofExcept (item.getObjVal? "key")
        let theoremName ← IO.ofExcept (key.getObjValAs? String "theorem")
        let owner ← IO.ofExcept (key.getObjValAs? String "registration_module")
        unless theoremName.startsWith "D5." && owner.startsWith "Reg." do
          throw <| IO.userError s!"invalid source-family record in {name}"
      count := count + records.size
    unless count == recordCount do throw <| IO.userError s!"wrong record count in {name}"
  let inventory ← managedInput "CyclicSourceInventory" CyclicSourceInventory.canonical
  let sources ← IO.ofExcept (inventory.getObjValAs? (Array Json) "sources")
  let retired ← IO.ofExcept (inventory.getObjValAs? (Array String) "retired_names")
  unless sources.size == 5 && retired.size == 7 do
    throw <| IO.userError "cyclic source inventory changed"
