import LeanInformationAuditInterface.Contract.Catalog
#check LeanInformationAudit.Contract.ExpectedOccurrence

open LeanInformationAudit.Contract

example (expected : ExpectedOccurrence) : expected.statement := expected.proof

example (_expected : ExpectedOccurrence) : True := by
  fail_if_success have h : False := _expected.proof
  trivial
