import ResidualContextualBinaryNative
import ResidualGuardSupportSourceExamples
import ResidualTerminalCertificates

namespace CanonicalResidual.ContextualBinaryPivot

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

theorem eightSigns_first_projection :
    (summary (GuardSupport.SourceProjection.eightSigns,0)).elim false (·.contains []) = true := by
  decide +kernel

theorem eightSigns_rejected : probeThree GuardSupport.SourceProjection.eightSigns = some false := by
  rw [probeThree,GuardSupport.SourceProjection.eightSigns_still_open]
  decide +kernel

def contextExample : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,false),(3,true),(4,true)],[(3,false),(1,true)],[(4,false),(2,true)]]

def unframed (p : BoundedPivot.Input) : List (CNF Nat) := [BoundedPivot.phase p false,BoundedPivot.phase p true]

theorem example_unframed_obstruction :
    ¬ ∃ g : CNF Nat, (∀ r ∈ g, r.length ≤ 2) ∧
      ∀ a : Nat → Bool, g.eval a = true ↔ ∃ f ∈ unframed (contextExample,0), f.eval a = true := by
  let a (x : Nat) := x == 1
  let b (x : Nat) := x == 2
  let c (x : Nat) := x == 3
  have bad : TerminalCertificate.majorityCheck (unframed (contextExample,0)) a b c = true := by decide +kernel
  exact TerminalCertificate.no_binary_representation bad

theorem example_framed_summary : (summary (contextExample,0)).isSome = true := by
  decide +kernel

theorem example_sat : attempt contextExample = some true := by
  decide +kernel

def signCycle : CNF Nat :=
  [[(0,true),(1,false),(3,false)],[(1,true),(2,false),(4,false)],[(2,true),(3,false),(5,false)],
   [(3,true),(4,false),(6,false)],[(4,true),(5,false),(0,false)],[(5,true),(6,false),(1,false)],
   [(6,true),(0,false),(2,false)]]

theorem signCycle_has_model : signCycle.Satisfiable := ⟨fun _ => false,by decide +kernel⟩

private def cycleVoter (v flip x : Nat) : Bool :=
  let offset := (x + 7 - v) % 7
  let value := ([1,3,5] : List Nat).contains offset
  if offset == flip then !value else value

theorem signCycle_majority_failure (v : Nat) (hv : v < 7) :
    TerminalCertificate.majorityCheck (phases (signCycle,v))
      (cycleVoter v 1) (cycleVoter v 3) (cycleVoter v 4) = true := by
  interval_cases v <;> decide +kernel

theorem signCycle_fixed : pick signCycle = none := by
  apply List.find?_eq_none.mpr
  intro v present
  have names : signCycle.distinctVars.all (fun w => decide (w < 7)) = true := by decide +kernel
  have hv := of_decide_eq_true (List.all_eq_true.mp names v present)
  have no : summary (signCycle,v) = none := TerminalCertificate.checked_none (signCycle_majority_failure v hv)
  simp [no]

theorem signCycle_branch_unknown : attempt signCycle = none := by
  have one : step signCycle = signCycle := by simp [step,signCycle_fixed]
  have run : close signCycle = signCycle := by rw [close,Function.iterate_fixed one]
  simp only [attempt,run]
  decide +kernel

end CanonicalResidual.ContextualBinaryPivot

#print axioms CanonicalResidual.ContextualBinaryPivot.eightSigns_rejected
#print axioms CanonicalResidual.ContextualBinaryPivot.example_unframed_obstruction
#print axioms CanonicalResidual.ContextualBinaryPivot.signCycle_branch_unknown
