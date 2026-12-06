import lakefile
import Lake.Load.Workspace

def checkScripts (directory : System.FilePath) : IO Unit := do
  let (elan, some lean, some lake) ← Lake.findInstall? | throw <| IO.userError "missing Lean/Lake installation"
  let env ← IO.ofExcept (← (Lake.Env.compute lake lean elan (some true)).toBaseIO)
  IO.FS.writeFile (directory / "lakefile.toml") "name = \"Fixture\"\n[[lean_lib]]\nname = \"Fixture\"\n"
  let some ws ← (Lake.loadWorkspaceRoot { lakeEnv := env, wsDir := directory }).toBaseIO
    | throw <| IO.userError "cannot load the fixture package"
  let ctx := Lake.mkLakeContext ws
  for (script, diagnostic) in [(reportScope,"reportScope requires request and output paths"), (compileReportModules,"compileReportModules requires a module list file"), (frozenDependencies,"frozenDependencies requires request and output paths"), (shardModuleReports,"shardModuleReports requires a request file")] do
    let result ← ((script []).run ctx).toBaseIO
    match result with
    | .error err => unless err.toString == diagnostic do throw <| IO.userError err.toString
    | .ok _ => throw <| IO.userError "accepted missing arguments"
  let request := directory / "request.json"
  IO.FS.writeFile request "[]"
  unless (← (compileReportModules [request.toString]).run ctx) == 0 do throw <| IO.userError "empty compiler input"
  IO.FS.writeFile request "[\"MissingModule\"]"
  let rejected ← ((compileReportModules [request.toString]).run ctx).toBaseIO
  unless rejected matches .error (.userError "prepare: unknown Lean module MissingModule") do throw <| IO.userError "accepted unknown compiler input"

#eval IO.FS.withTempDir checkScripts
