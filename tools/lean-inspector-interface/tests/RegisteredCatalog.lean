import LeanInformationAuditInterface.Contract.Catalog
#check LeanInformationAudit.Contract.ExpectedOccurrence

open LeanInformationAudit.Contract

example (expected : ExpectedOccurrence) : expected.statement := expected.proof

example (expected : ExpectedOccurrence) : True := by
  fail_if_success have h : False := expected.proof
  trivial
