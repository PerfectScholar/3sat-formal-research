import AffineConditionalSyndromeSharedPivotNative

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedPivot

open Cslib.Logic.PL
open SharedChoice (Groups Safe)

private def mixed : Groups :=
  [([(0,true)],[(5,true)]), ([(1,true)],[(0,false)])]

private def unit : CNF Nat := [[(0,true)]]

private def balanced : CNF Nat :=
  [[(0,true),(1,true),(2,true)], [(0,false),(1,false),(2,false)]]

theorem mixed_decided_before_pairs :
    SharedPure.decideSafety mixed = none ∧ (pool mixed).length = 1 ∧ decideSafety mixed = some true := by
  decide +kernel

theorem mixed_switches_are_opposite :
    part mixed false = [[(0,true)]] ∧ part mixed true = [[(0,false)]] := by
  decide +kernel

theorem unit_witness_found : decideSafety (SharedTernary.challenge unit) = some false := by
  rw [decideSafety,challenge_pool,uniqueQuery_switches]
  decide +kernel

theorem balanced_still_open : decideSafety (SharedTernary.challenge balanced) = none := by
  rw [decideSafety,challenge_pool,uniqueQuery_switches]
  decide +kernel

theorem balanced_has_witness : ¬ Safe (SharedTernary.challenge balanced) := by
  apply SharedTernary.sat_implies_unsafe (by simp [balanced])
  exact ⟨fun x => x == 0,by decide +kernel⟩

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedPivot
