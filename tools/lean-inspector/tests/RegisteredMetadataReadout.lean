import InformationSourceFixture
#check InformationSourceFixture.metadataReadout

open Lean

run_meta do
  let .defnInfo original ← getConstInfo ``InformationSourceFixture.compositeReadout
    | throwError "missing the original composite readout"
  let .defnInfo wrapped ← getConstInfo ``InformationSourceFixture.metadataReadout
    | throwError "missing the metadata readout"
  let .mdata _ signature := wrapped.type
    | throwError "the readout lost its type metadata"
  unless signature == original.type && wrapped.value == original.value do
    throwError "the readout changed while adding metadata"

example : InformationSourceFixture.metadataReadout (some (-1)) = true := rfl
