import lakefile
import Lake.Load.Workspace

open System Lean Lake

private def checkScripts (directory : FilePath) : IO Unit := do
  let (elan, some lean, some lake) ← findInstall?
    | throw <| IO.userError "missing Lean or Lake installation"
  let env ← IO.ofExcept (← (Env.compute lake lean elan (some true)).toBaseIO)
  IO.FS.writeFile (directory / "lakefile.toml") "name = \"Fixture\"\n[[lean_lib]]\nname = \"Fixture\"\n"
  IO.FS.writeFile (directory / "lean-toolchain") (← IO.FS.readFile "lean-toolchain")
  IO.FS.writeFile (directory / "Fixture.lean") "import Init\ndef fixtureValue : Nat := 7\n"
  let some ws ← (loadWorkspaceRoot { lakeEnv := env, wsDir := directory }).toBaseIO
    | throw <| IO.userError "cannot load the fixture package"
  let ctx := mkLakeContext ws
  let cases := [
    (reportScope, "reportScope requires request and output paths"),
    (compileReportModules, "compileReportModules requires a module list file"),
    (frozenDependencies, "frozenDependencies requires request and output paths"),
    (shardModuleReports, "shardModuleReports requires a request file")]
  for (script, diagnostic) in cases do
    match ← ((script []).run ctx).toBaseIO with
    | .error err => unless err.toString == diagnostic do throw err
    | .ok _ => throw <| IO.userError "accepted missing arguments"
  let request := directory / "request.json"
  let output := directory / "scope.json"
  IO.FS.writeFile request "{\"roots\":[\"Fixture\"],\"modules\":[\"Fixture\"],\"utilities\":[],\"utility_inputs\":[]}"
  unless (← (reportScope [request.toString, output.toString]).run ctx) == 0 do
    throw <| IO.userError "reportScope failed"
  let graph ← IO.ofExcept (Json.parse (← IO.FS.readFile output))
  let rows ← IO.ofExcept (graph.getObjValAs? (Array Json) "modules")
  unless rows.size == 1 && (rows[0]!.getObjValAs? String "source_path").toOption == some "Fixture.lean"
      && ((rows[0]!.getObjValAs? (Array String) "imports").toOption.getD #[]).contains "Init" do
    throw <| IO.userError "missing the selected fixture or its direct Init import"
  IO.FS.writeFile request "[\"Fixture\"]"
  unless (← (compileReportModules [request.toString]).run ctx) == 0 do
    throw <| IO.userError "registered compiler input failed"
  unless ← (directory / ".lake/build/lib/lean/Fixture.olean").pathExists do
    throw <| IO.userError "missing the compiled fixture object"
  IO.FS.writeFile request "[\"MissingModule\"]"
  let rejected ← ((compileReportModules [request.toString]).run ctx).toBaseIO
  unless rejected matches .error (.userError "prepare: unknown Lean module MissingModule") do
    throw <| IO.userError "accepted unknown compiler input"

#eval IO.FS.withTempDir checkScripts
