import Lean
import LeanInformationAuditRegTests.Fixtures.CompiledInputs

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let owner := `LeanInformationAuditRegTests.Fixtures.CompiledInputs
  let some index := env.getModuleIdx? owner | throwError "missing compiled input fixture"
  let imports := env.header.moduleData[index.toNat]!.imports.map (·.module)
  for required in #[`Reg.Catalogs.IffRegistrations, `Reg.Catalogs.PointwiseDisequalityRegistrations.SealedCatalog,
      `Reg.Catalogs.SharedInformationRoot.SealedCatalog, `Reg.D5.S3.Fourier.Asymptotics.CountableGaussianQuadraticLimit,
      `Reg.D5.S3.Estimation.DataProcessing.FiniteHistoryConditionalExpectation] do
    unless imports.contains required && env.header.moduleNames.contains required do
      throwError "compiled input fixture lost the direct Reg dependency {required}"
