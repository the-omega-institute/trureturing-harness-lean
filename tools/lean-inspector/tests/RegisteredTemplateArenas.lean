import LeanInformationAuditRegTests.Fixtures.TemplateBodies
import LeanInformationAuditRegTests.Research.CohortArena
import LeanInformationAuditRegTests.Research.RegistrationGates.StatementAliasMemo.SharedArenaFiniteTemplates

open LeanInformationAudit.Tests
open LeanInformationAudit.Tests.RegistrationGates.StatementAliasMemo.SharedArenaFiniteTemplates

example : (DeclaredTemplates.symbolicPointwise (fun _ : Unit => false) (fun _ => true)).readout false () = false := rfl
example : (DeclaredTemplates.symbolicPointwise (fun _ : Unit => false) (fun _ => true)).readout true () = true := rfl

example : CohortArena.arena.Law CohortArena.good ∧ ¬CohortArena.arena.Law CohortArena.bad :=
  CohortArena.lawVariation
example : CohortArena.bad.readout () false = true := rfl

example : (interventionFiniteRealization (fun _ : Unit => 3) (fun _ => 11)).readout false () = (3 : Fin 16) := rfl
example : (interventionFiniteRealization (fun _ : Unit => 3) (fun _ => 11)).readout true () = (11 : Fin 16) := rfl
example : (observationFiniteRealization (fun _ : Unit => 3) (fun _ => 11)).readout false () = (3 : Fin 16) := rfl
example : (observationFiniteRealization (fun _ : Unit => 3) (fun _ => 11)).readout true () = (11 : Fin 16) := rfl
