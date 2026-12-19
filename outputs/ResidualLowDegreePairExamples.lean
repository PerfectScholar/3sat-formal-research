import ResidualLowDegreePairNative

namespace CanonicalResidual.LowDegreePair.Examples

open Cslib.Logic.PL
open SingletonScope (normalize neighbors)

private def shared : CNF Nat :=
  [[(0,true),(1,true),(3,true)],[(2,true),(4,true),(5,true)],
   [(3,false),(4,true)],[(3,false),(5,true)]]

private def positive : CNF Nat := [(0,true),(1,true),(2,true)] :: shared

private def cube : CNF Nat := TwoTerminal.bits.flatMap fun p =>
  [[(0,p.1),(1,p.2),(2,false)],[(0,p.1),(1,p.2),(2,true)]]

private def negative : CNF Nat := cube ++ shared

private def prism : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(3,true),(4,true),(5,true)],
   [(0,false),(3,true)],[(1,false),(4,true)],[(2,false),(5,true)]]

set_option maxHeartbeats 1200000 in
theorem exposes_singleton :
    LowDegreeProjection.pick (normalize positive) = none ∧
      (first (normalize positive)).isSome = true ∧
      (LowDegreeProjection.pick (step (normalize positive))).isSome = true := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem obtains_both_decisions :
    LowDegreeProjection.run positive = none ∧ LowDegreeProjection.run negative = none ∧
      run positive = some true ∧ run negative = some false := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem prism_stalls :
    (prism.distinctVars.all fun v => (neighbors prism v).length == 3) = true ∧
      (candidates prism).length = 18 ∧ LowDegreeProjection.pick prism = none ∧
      first prism = none ∧ run prism = none := by decide +kernel

theorem prism_satisfiable : prism.Satisfiable := ⟨fun _ => true,by decide +kernel⟩

end CanonicalResidual.LowDegreePair.Examples
