import LeanInformationAuditInterface.Contract.Registration
#check LeanInformationAudit.Contract.Registration

open LeanInformationAudit.Contract

example {P : Prop} {target : P} {Readout From : Type} {Residual : Sort u}
    (registration : Registration target Readout From Residual) :
    Obligation registration.realization.Sensitivity := registration.sensitivity

example {P : Prop} {target : P} {Readout From : Type} {Residual : Sort u}
    (registration : Registration target Readout From Residual) : True := by
  fail_if_success have h : registration.realization.Sensitivity := registration.sensitivity
  trivial
