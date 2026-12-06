import LeanInformationAuditInterface.Contract.Implementation
#check LeanInformationAudit.Contract.Implementation.VariationEvidence

open LeanInformationAudit.Contract

example {P : Prop} (implementation : Implementation P)
    (evidence : implementation.VariationEvidence) : Obligation implementation.Variation := evidence

example {P : Prop} (implementation : Implementation P)
    (_evidence : implementation.VariationEvidence) : True := by
  fail_if_success have h : implementation.Variation := _evidence
  trivial
