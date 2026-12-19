import ResidualLinearPacketSyndromeFanoCompile
import ResidualLinearPacketSyndromeFanoAnswers
import ResidualLinearPacketSyndromeFanoPairProjection

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.FanoMenus

open _root_.BooleanWitnessAlgebra.Conditional.Syndrome

set_option maxHeartbeats 6000000
set_option maxRecDepth 15000

attribute [local irreducible] Closure.closed RePair.HasSum

theorem all_pair_patterns (flip : Bool) (i j : Fin 21) (different : i ≠ j) (a b : Bool) :
    DemandPairs.possible (Closure.closed (menus flip),(i.val,j.val),(a,b)) = true := by
  rw [closed_tables]
  exact expected_pair_patterns flip i j different a b

def PairTable := Fin 21 → Fin 21 → Bool → Bool → Bool

def observations (q : Instance) : Blocks × Bits × Bits × PairTable :=
  (q.2,DemandEnvelope.lower q,DemandEnvelope.upper q,
    fun i j a b => if i = j then a == b else DemandPairs.possible (q,(i.val,j.val),(a,b)))

theorem equal_observations :
    observations (Closure.closed (menus false)) = observations (Closure.closed (menus true)) := by
  have sameBounds :
      (Closure.closed (menus false)).2 = (Closure.closed (menus true)).2 ∧
      DemandEnvelope.lower (Closure.closed (menus false)) =
        DemandEnvelope.lower (Closure.closed (menus true)) ∧
      DemandEnvelope.upper (Closure.closed (menus false)) =
        DemandEnvelope.upper (Closure.closed (menus true)) := by
    rw [closed_tables,closed_tables]
    decide +kernel
  refine Prod.ext sameBounds.1 (Prod.ext sameBounds.2.1 (Prod.ext sameBounds.2.2 ?_))
  funext i j a b
  by_cases eq : i = j
  · simp [observations,eq]
  · simpa only [observations,ite_eq_right eq] using
      (all_pair_patterns false i j eq a b).trans (all_pair_patterns true i j eq a b).symm

theorem no_decider_from_pair_information (decider : Blocks × Bits × Bits × PairTable → Bool) :
    ¬ ∀ ms : Menus, PairBatch.Simple.simpleCheck (allEdges ms) = true →
      (decider (observations (Closure.closed ms)) = true ↔ RePair.HasSum (Closure.closed ms)) := by
  intro correct
  have yes := (correct (menus true) (menus_simple true)).mpr opposite_answers.2
  rw [← equal_observations] at yes
  exact opposite_answers.1 ((correct (menus false) (menus_simple false)).mp yes)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.FanoMenus
