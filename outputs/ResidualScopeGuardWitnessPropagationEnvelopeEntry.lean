import ResidualScopeGuardWitnessPropagationEnvelopeNative
import ResidualScopeGuardWitnessObligationsEntry

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.Envelope

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1000000

local notation "normalize" => SemanticSupport.ForcedFlood.Detach.normalize

def automatic (f : CNF Nat) : Option Bool := run (f,pool f)

theorem automatic_poly : ComputableInPolyTime automatic encCNF (encOption encBool) :=
  run_poly.comp (id'.prod pool_poly)

def solve (k : Nat) (f : CNF Nat) : Option Bool :=
  (automatic (normalize k f)).orElse (fun _ => Obligations.solve k f)

theorem solve_exact {k : Nat} {f : CNF Nat} {b : Bool} (answer : solve k f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : automatic (normalize k f) with
  | none => exact Obligations.solve_exact (by simpa [solve,h] using answer)
  | some a =>
    have eq : a = b := by simpa [solve,h] using answer
    subst b
    have resolved : run (normalize k f,pool (normalize k f)) = some a := h
    exact (run_exact resolved).trans (SemanticSupport.ForcedFlood.Detach.normalize_sat k f)

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) encCNF (encOption encBool) := by
  have first := automatic_poly.comp (SemanticSupport.ForcedFlood.Detach.normalize_poly k)
  have code := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) first
    (Obligations.solve_poly k) ((optionSome encBool).comp (snd encCNF encBool))
  exact code.of_enc_eq fun f => by cases h : automatic (normalize k f) <;> simp [solve,h]

theorem solve_retains {k : Nat} {f : CNF Nat} {b : Bool} (older : Obligations.solve k f = some b) :
    solve k f = some b := by
  cases h : solve k f with
  | none => unfold solve at h; cases first : automatic (normalize k f) <;> simp [first,older] at h
  | some a => exact congrArg some (Bool.eq_iff_iff.mpr ((solve_exact h).trans (Obligations.solve_exact older).symm))

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.Envelope
