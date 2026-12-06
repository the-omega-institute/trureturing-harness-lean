import LeanInformationAuditInterface.Contract.Analysis.Source
#check LeanInformationAudit.Analysis.Source.ofRegistration

open LeanInformationAudit.Analysis
open D5.S3.ConceptDynamics.InformationEscape

example {P : Prop} (occurrence : P) {arena : DependentFamily.Arena}
    (registration : DependentFamily.Registration arena P)
    (reconstruction : Reconstruction P (arena.Law registration.actual))
    (selection : LeanInformationAudit.Contract.SourceSelection) :
    (Source.ofRegistration occurrence registration reconstruction selection).selection = selection := rfl

example {P : Prop} (occurrence : P) {arena : DependentFamily.Arena}
    (registration : DependentFamily.Registration arena P)
    (reconstruction : Reconstruction P (arena.Law registration.actual))
    (selection : LeanInformationAudit.Contract.SourceSelection) :
    (Source.ofRegistration occurrence registration reconstruction selection).actual = registration.actual := rfl

example : True := by
  fail_if_success have h : Reconstruction True False := .exact
  trivial
