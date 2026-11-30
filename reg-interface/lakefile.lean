import Lake

open Lake DSL Lean

package leanInspectorInterface where
  packagesDir := "../.."
  buildDir := "../../../build/lean-inspector/reg-interface"
  weakLeanArgs := #["-j1"]

require trureturing from "../../../.."

@[default_target]
lean_lib LeanInformationAuditInterface where
  srcDir := "../tools/lean-inspector-interface"
  roots := #[`LeanInformationAuditInterface]
  globs := #[.submodules `LeanInformationAuditInterface]

/-- Resolve interface module paths in the calling Reg workspace before any compilation. -/
script interfacePaths args do
  let ws ← getWorkspace
  let mut rows := #[]
  for name in args do
    let some mod := ws.findTargetModule? name.toName
      | throw <| IO.userError s!"module missing from the Lake workspace: {name}"
    unless mod.pkg.baseName == `leanInspectorInterface do
      throw <| IO.userError s!"module belongs to {mod.pkg.baseName}: {name}"
    rows := rows.push #[mod.leanFile.toString, mod.oleanFile.toString]
  IO.println (toJson rows).compress
  return 0
