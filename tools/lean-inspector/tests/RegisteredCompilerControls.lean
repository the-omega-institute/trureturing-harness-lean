import LeanInformationAuditRegAnalysis.OutputSyntax
import LeanInformationAuditRegTests.ContractControl

open Lean Elab Command

run_cmd do
  let env ← getEnv
  for (source, kind) in #[
    ("#stage_information_analysis A B", `LeanInformationAudit.stageInformationAnalysisCmd),
    ("#export_information_analysis A B", `LeanInformationAudit.exportInformationAnalysisCmd),
    ("#export_information_analysis A B output \"report\" analysis_output \"analysis\" ascii_output \"ascii\"",
      `LeanInformationAudit.exportInformationAnalysisCmd)] do
    let parsed ← ofExcept (Parser.runParserCategory env `command source)
    unless parsed.getKind == kind do throwError "wrong command parser for {source}"
  if (Parser.runParserCategory env `command "#stage_information_analysis A").isOk then
    throwError "staging accepted a missing identifier"

open LeanInformationAuditRegTests.ContractControl

run_meta do
  let encoded ← read "{\"modules\":[1,2]}"
  unless encoded == Json.mkObj [("modules", toJson #[1, 2])] do
    throwError "compiler control changed the decoded payload"
  let rejected ← try
    discard <| read "{"
    pure false
  catch error =>
    pure ((← error.toMessageData.toString).contains "control:result_json:")
  unless rejected do throwError "compiler control accepted malformed JSON"
  let checked := kernelEnvironment (← getEnv)
  unless checked.header.trustLevel == 0 do throwError "kernel control did not set zero trust"
  publish `registeredCompilerPayload encoded

#guard registeredCompilerPayload == "{\"modules\":[1,2]}"
