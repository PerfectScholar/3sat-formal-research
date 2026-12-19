import ResidualScopeGuardWitnessChainsNative
import ResidualScopeGuardWitnessBatchEntry

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Chains

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

local notation "normalize" => SemanticSupport.ForcedFlood.Detach.normalize

def solve (k : Nat) (f : CNF Nat) : Option Bool :=
  (PooledUnits.solve (contract (normalize k f))).orElse (fun _ => Detached.solve k f)

theorem solve_exact {k : Nat} {f : CNF Nat} {b : Bool} (h : solve k f = some b) :
    b = true ↔ f.Satisfiable := by
  cases first : PooledUnits.solve (contract (normalize k f)) with
  | none => exact Detached.solve_exact (by simpa [solve,first] using h)
  | some x =>
    have eq : x = b := by simpa [solve,first] using h
    subst b
    exact (PooledUnits.solve_exact first).trans ((contract_sat _).trans
      (SemanticSupport.ForcedFlood.Detach.normalize_sat k f))

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) encCNF (encOption encBool) := by
  have first := PooledUnits.solve_poly.comp (contract_poly.comp (SemanticSupport.ForcedFlood.Detach.normalize_poly k))
  have run := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) first
    (Detached.solve_poly k) ((optionSome encBool).comp (snd encCNF encBool))
  exact run.of_enc_eq fun f => by cases h : PooledUnits.solve (contract (normalize k f)) <;> simp [solve,h]

theorem solve_retains {k : Nat} {f : CNF Nat} {b : Bool} (old : Detached.solve k f = some b) :
    solve k f = some b := by
  cases h : solve k f with
  | none =>
    unfold solve at h
    cases first : PooledUnits.solve (contract (normalize k f)) <;> simp [first,old] at h
  | some a =>
    have eq : a = b := Bool.eq_iff_iff.mpr ((solve_exact h).trans (Detached.solve_exact old).symm)
    exact congrArg some eq

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Chains
