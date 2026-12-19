import ResidualScopeGuardWitnessObligationsNative
import ResidualScopeGuardWitnessChainsEntry

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Obligations

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1000000

local notation "normalize" => SemanticSupport.ForcedFlood.Detach.normalize

def automatic (f : CNF Nat) : Option (CNF Nat) := project (f,pool f)

theorem automatic_poly : ComputableInPolyTime automatic encCNF (encOption encCNF) :=
  project_poly.comp (id'.prod pool_poly)

def trySolve (f : CNF Nat) : Option Bool := (automatic f).bind PooledUnits.solve

theorem trySolve_exact {f : CNF Nat} {b : Bool} (answer : trySolve f = some b) : b = true ↔ f.Satisfiable := by
  unfold trySolve at answer
  cases h : automatic f with
  | none => simp [h] at answer
  | some g =>
    have sound := PooledUnits.solve_exact (show PooledUnits.solve g = some b by simpa [h] using answer)
    exact sound.trans (project_sat h)

theorem trySolve_poly : ComputableInPolyTime trySolve encCNF (encOption encBool) := by
  have code := optionElimWithInput (body := fun (_ : CNF Nat) g => PooledUnits.solve g)
    automatic_poly (const none) (PooledUnits.solve_poly.comp (snd encCNF encCNF))
  exact code.of_enc_eq fun f => by cases h : automatic f <;> simp [trySolve,h]

def solve (k : Nat) (f : CNF Nat) : Option Bool := (trySolve (normalize k f)).orElse (fun _ => Chains.solve k f)

theorem solve_exact {k : Nat} {f : CNF Nat} {b : Bool} (answer : solve k f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : trySolve (normalize k f) with
  | none => exact Chains.solve_exact (by simpa [solve,h] using answer)
  | some a =>
    have eq : a = b := by simpa [solve,h] using answer
    subst b
    exact (trySolve_exact h).trans (SemanticSupport.ForcedFlood.Detach.normalize_sat k f)

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) encCNF (encOption encBool) := by
  have first := trySolve_poly.comp (SemanticSupport.ForcedFlood.Detach.normalize_poly k)
  have code := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) first
    (Chains.solve_poly k) ((optionSome encBool).comp (snd encCNF encBool))
  exact code.of_enc_eq fun f => by cases h : trySolve (normalize k f) <;> simp [solve,h]

theorem solve_retains {k : Nat} {f : CNF Nat} {b : Bool} (older : Chains.solve k f = some b) : solve k f = some b := by
  cases h : solve k f with
  | none => unfold solve at h; cases first : trySolve (normalize k f) <;> simp [first,older] at h
  | some a => exact congrArg some (Bool.eq_iff_iff.mpr ((solve_exact h).trans (Chains.solve_exact older).symm))

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Obligations
