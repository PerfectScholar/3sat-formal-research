import ResidualIncidenceAutarkyNative
import ResidualPrivatePairBatchExample

namespace CanonicalResidual.IncidenceAutarky

open Cslib.Logic.PL
open BooleanWitnessAlgebra.Conditional.Syndrome

private def fourRows : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,false),(2,false)],
    [(0,false),(1,true),(2,false)],[(0,false),(1,false),(2,true)]]

theorem four_row_class_missing :
    let f := PrivatePairBatch.residual (SharedPivot.uniqueQuery fourRows)
    let ns := zone f 0
    ns.length = 3 ∧ (patterns f ns).length = 4 ∧ missing f ns = true ∧ erase f = [] := by
  simp only
  rw [SharedPivot.uniqueQuery_switches]
  decide +kernel

theorem four_rows_recovered : PrivatePairBatch.decideSafety (SharedTernary.challenge fourRows) = none ∧
    decideSafety (SharedTernary.challenge fourRows) = some false := by
  refine ⟨PrivatePairBatch.four_rows_still_wide.2.2,?_⟩
  rw [decideSafety,SharedPivot.challenge_pool,SharedPivot.uniqueQuery_switches]
  decide +kernel

private def guardedFull (last : Bool) : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,false),(2,true)],
    [(0,false),(1,true),(2,true)],[(0,false),(1,false),(2,last)],[(2,true),(2,false)]]

theorem saturated_count_same :
    ((zone (guardedFull true) 0).length = 2 ∧ (zone (guardedFull false) 0).length = 2) ∧
    missing (guardedFull true) (zone (guardedFull true) 0) = false ∧
    missing (guardedFull false) (zone (guardedFull false) 0) = false := by
  decide +kernel

theorem saturated_boundary_distinguishes :
    cofactorOn ((guardedFull true,zone (guardedFull true) 0),[]) = false ∧
    cofactorOn ((guardedFull true,zone (guardedFull true) 0),[2]) = true ∧
    cofactorOn ((guardedFull false,zone (guardedFull false) 0),[]) = true ∧
    cofactorOn ((guardedFull false,zone (guardedFull false) 0),[2]) = true := by
  decide +kernel

private def regroupBase : CNF Nat := [[(0,true),(1,true)],[(0,false),(1,false)]]

private def cascade : CNF Nat := regroupBase ++ [[(1,true),(2,true)]]

theorem deletion_exposes_class : erase cascade = regroupBase ∧ erase regroupBase = [] := by
  decide +kernel

end CanonicalResidual.IncidenceAutarky
