import ResidualScopeGuardStarTriangleFreeDetach
import ResidualSemanticSupportForcedFloodDetachNative

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1200000
local notation "trimPockets" => SemanticSupport.ForcedFlood.Detach.normalize

theorem proposal_counts (k : Nat) (f c : CNF Nat) (port : Nat) :
    (SemanticSupport.ForcedFlood.plans k f).length = f.numVars ^ 2 ∧
      (SemanticSupport.ForcedFlood.Detach.atPort k c port).length = c.numVars := by
  simp [SemanticSupport.ForcedFlood.plans,TwoTerminal.endpointPairs,
    SemanticSupport.ForcedFlood.Detach.atPort,List.length_flatMap,List.map_const',
    CNF.length_distinctVars,pow_two]

theorem normalize_width (k : Nat) {f : CNF Nat} {w : Nat}
    (narrow : ∀ r ∈ f, r.length ≤ w) : ∀ r ∈ trimPockets k f, r.length ≤ w := by
  intro r used
  by_cases empty : r = []
  · simp [empty]
  · obtain ⟨q,inSource,sub⟩ := SemanticSupport.ForcedFlood.Detach.normalize_origin used empty
    exact sub.length_le.trans (narrow q inSource)

def solve (k : Nat) (f : CNF Nat) : Option Bool :=
  (PooledUnits.solve (trimPockets k f)).orElse (fun _ => PooledUnits.solve f)

theorem solve_exact {k : Nat} {f : CNF Nat} {b : Bool} (h : solve k f = some b) :
    b = true ↔ f.Satisfiable := by
  cases ran : PooledUnits.solve (trimPockets k f) with
  | none => exact PooledUnits.solve_exact (by simpa [solve,ran] using h)
  | some answer =>
    have same : answer = b := by simpa [solve,ran] using h
    subst b
    exact (PooledUnits.solve_exact ran).trans (SemanticSupport.ForcedFlood.Detach.normalize_sat k f)

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) encCNF (encOption encBool) := by
  have reduced := PooledUnits.solve_poly.comp (SemanticSupport.ForcedFlood.Detach.normalize_poly k)
  have run := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) reduced PooledUnits.solve_poly
    ((optionSome encBool).comp (snd encCNF encBool))
  exact run.of_enc_eq (fun f => by cases h : PooledUnits.solve (trimPockets k f) <;> simp [solve,h])

theorem solve_retains {k : Nat} {f : CNF Nat} {b : Bool} (old : PooledUnits.solve f = some b) :
    solve k f = some b := by
  cases found : PooledUnits.solve (trimPockets k f) with
  | none => simp [solve,found,old]
  | some a =>
    have same : a = b := Bool.eq_iff_iff.mpr
      ((PooledUnits.solve_exact found).trans
        ((SemanticSupport.ForcedFlood.Detach.normalize_sat k f).trans (PooledUnits.solve_exact old).symm))
    simp [solve,found,same]

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage
