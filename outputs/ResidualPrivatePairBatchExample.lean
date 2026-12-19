import ResidualPrivatePairBatchNative
import AffineConditionalSyndromeSharedPivotExample

namespace CanonicalResidual.PrivatePairBatch

open Cslib.Logic.PL
open BooleanWitnessAlgebra.Conditional.Syndrome

private def pathRegion : CNF Nat :=
  [[(0,true),(10,true)],[(1,true),(10,false),(11,true)],[(2,true),(11,false)]]

private def cycleRegion : CNF Nat :=
  [[(0,true),(10,true),(12,true)],[(1,true),(10,false),(11,true)],[(2,true),(11,false),(12,false)]]

theorem tree_emits_boundary : process pathRegion [10,11] = [[(0,true),(1,true),(2,true)]] := by
  decide +kernel

theorem cycle_emits_nothing : process cycleRegion [10,11,12] = [] := by
  decide +kernel

private def balanced : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)]]

private def fourRows : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,false),(2,false)],
    [(0,false),(1,true),(2,false)],[(0,false),(1,false),(2,true)]]

theorem balanced_projects_to_empty : residual (SharedPivot.uniqueQuery balanced) = [] := by
  rw [SharedPivot.uniqueQuery_switches]
  decide +kernel

theorem balanced_recovered : SharedPivot.decideSafety (SharedTernary.challenge balanced) = none ∧
    decideSafety (SharedTernary.challenge balanced) = some false := by
  refine ⟨SharedPivot.balanced_still_open,?_⟩
  rw [decideSafety,SharedPivot.challenge_pool,SharedPivot.uniqueQuery_switches]
  decide +kernel

theorem four_rows_still_wide : (residual (SharedPivot.uniqueQuery fourRows)).length = 4 ∧
    (residual (SharedPivot.uniqueQuery fourRows)).all (fun r => r.length == 3) = true ∧
    decideSafety (SharedTernary.challenge fourRows) = none := by
  rw [decideSafety,SharedPivot.challenge_pool,SharedPivot.uniqueQuery_switches]
  decide +kernel

theorem four_rows_has_model : (residual (SharedPivot.uniqueQuery fourRows)).Satisfiable := by
  apply (challenge_residual_exact (by simp [fourRows])).mpr
  exact ⟨fun _ => true,by decide +kernel⟩

end CanonicalResidual.PrivatePairBatch
