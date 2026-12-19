import ResidualIncidenceSaturatedNative

namespace CanonicalResidual.IncidenceSaturated

open Cslib.Logic.PL

private def controls (last : Nat) : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,false),(2,true)],
   [(0,false),(1,true),(3,true)],[(0,false),(1,false),(last,true)],
   [(2,false),(3,false)],[(2,false),(4,false)],[(3,false),(4,false)]]

private def positive : Input := (controls 3,0,1)
private def negative : Input := (controls 4,0,1)

theorem same_saturation :
    (IncidenceAutarky.patterns positive.1 (pairNames positive)).length = 4 ∧
    (IncidenceAutarky.patterns negative.1 (pairNames negative)).length = 4 ∧
    ready positive = true ∧ ready negative = true := by
  decide +kernel

theorem positive_table : bundle positive = ([(2,true)],[(2,true)],[(3,true)],[(3,true)]) := by
  decide +kernel

theorem negative_table : bundle negative = ([(2,true)],[(2,true)],[(3,true)],[(4,true)]) := by
  decide +kernel

theorem positive_boundary (a : Nat → Bool) : FourCube.Models (bundle positive) a ↔
    a 2 = true ∨ a 3 = true := by
  rw [positive_table]
  simp [FourCube.Models,FourCube.terms,BoundaryStates.Fits]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem positive_recovered : IncidenceAutarky.probe positive.1 = none ∧ probe positive.1 = some true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem negative_declines : FourCube.synth (bundle negative) = none ∧ compile negative = none := by
  rw [negative_table]
  constructor
  · decide +kernel
  · rw [compile,negative_table]
    decide +kernel

theorem negative_boundary (a : Nat → Bool) : FourCube.Models (bundle negative) a ↔
    a 2 = true ∨ a 3 = true ∨ a 4 = true := by
  rw [negative_table]
  simp [FourCube.Models,FourCube.terms,BoundaryStates.Fits]

theorem negative_not_binary (g : CNF Nat) (width : ∀ r ∈ g, r.length ≤ 2) :
    ¬ ∀ a, GuardedCoreProjection.Projects g (FourCube.names (bundle negative)) a ↔
      (a 2 = true ∨ a 3 = true ∨ a 4 = true) := by
  intro exact
  apply FourCube.decline_no_binary negative_declines.1 g width
  intro a
  exact (exact a).trans (negative_boundary a).symm

end CanonicalResidual.IncidenceSaturated
