import DependencyReadoutMain
#check main

open Lean

#eval IO.FS.withTempDir fun directory => do
  let original ← IO.currentDir
  let root ← IO.FS.realPath directory
  IO.FS.writeFile (root / "lakefile.toml") "name = \"readoutConsumer\"\n"
  IO.FS.writeFile (root / "lean-toolchain") (← IO.FS.readFile (original / "lean-toolchain"))
  IO.Process.setCurrentDir root
  try
    let request := root / "request.json"
    let destination := root / "result.json"
    let moduleName := "DependencyReadoutMain"
    IO.FS.writeFile request (Json.mkObj [("modules", toJson #[moduleName])]).compress
    unless (← main [request.toString, destination.toString]) == 0 do
      throw <| IO.userError "readout command rejected its request"
    let report ← IO.ofExcept (Json.parse (← IO.FS.readFile destination))
    let rows ← IO.ofExcept (report.getObjValAs? (Array Json) "modules")
    unless rows.size == 1 &&
        (rows[0]!.getObjValAs? String "module").toOption == some moduleName &&
        (rows[0]!.getObjValAs? String "status").toOption == some "ok" do
      throw <| IO.userError "missing the requested compiled module"
    let rejected ← try
      discard <| main [request.toString]
      pure false
    catch error =>
      pure (error.toString.contains "requires request and destination paths")
    unless rejected do throw <| IO.userError "readout command accepted a missing destination"
  finally
    IO.Process.setCurrentDir original
