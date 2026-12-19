import ResidualSingletonScopeNative

namespace CanonicalResidual.SingletonScope.Examples

open Cslib.Logic.PL

private def gate (v : Nat) (b c : Bool) : CNF Nat :=
  [[(0,b),(1,c),(v,true)],[(0,b),(1,c),(v,false)]]

private def equal (v : Nat) : CNF Nat := gate v false true ++ gate v true false
private def unequal (v : Nat) : CNF Nat := gate v true true ++ gate v false false

private def positiveCase : CNF Nat := equal 2 ++ equal 3
private def negativeCase : CNF Nat := equal 2 ++ unequal 3

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 15000 in
theorem no_binary_markers :
    ScopedComponentProjection.runAutomatic 1 positiveCase = none ∧
    ScopedComponentProjection.runAutomatic 1 negativeCase = none ∧
    scope (normalize positiveCase) = [0,1] ∧ scope (normalize negativeCase) = [0,1] ∧
    run positiveCase = some true ∧ run negativeCase = some false := by
  simp only [ScopedComponentProjection.automatic_agrees,run,runClean,ScopedComponentProjection.run_agrees]
  decide +kernel

private def repeated : CNF Nat :=
  [[(0,true),(0,false),(7,true)],[(8,false),(8,false),(8,false)],
   [(3,true),(1,false),(2,true)],[(2,false),(1,true),(3,false)]]

set_option maxHeartbeats 1300000 in
theorem cleans_repeated_and_tautological :
    normalize repeated =
      [[(8,false)],[(3,true),(1,false),(2,true)],[(2,false),(1,true),(3,false)]] ∧
    run repeated = some true := by
  simp only [run,runClean,ScopedComponentProjection.run_agrees]
  decide +kernel

private def dense : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(3,true)],
   [(0,true),(2,true),(3,true)],[(1,true),(2,true),(3,true)]]

theorem dense_uncovered :
    run dense = none ∧ dense.Satisfiable ∧
      ¬ ∃ ports : List Nat, ScopedParallelProjection.Covered 1 (normalize dense,ports) := by
  have no : run dense = none := by
    simp only [run,runClean,ScopedComponentProjection.run_agrees]
    decide +kernel
  refine ⟨no,⟨fun _ => true,by decide +kernel⟩,?_⟩
  intro existsCover
  have answer := (run_finishes_iff dense).mpr existsCover
  simp [no] at answer

end CanonicalResidual.SingletonScope.Examples
