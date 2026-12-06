import LeanInformationAuditInterface.Contract.Core
#check LeanInformationAudit.Contract.Ref

open LeanInformationAudit.Contract

example {T : Type} (x : T) : (Ref.mk x).value = x := rfl

example : True := by
  fail_if_success have h : ExactMatch true false := .exact
  trivial
