import ResidualChoiceHallNative

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.HallProbe

open ConflictTransversal.ClassRelaxation Cslib.Logic.PL

private def control (same : Bool) : CNF Nat :=
  [[(0,true)],[(0,same)],[(0,!same),(1,true)],[(1,true),(2,true)],[(1,false),(3,true)]]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem prunes_external_pair_and_keeps_solution :
    let q := labeled (control true)
    measure q 1 = some 1 ∧ fullCore q = [0,1] ∧ (pool q).length = 2 ∧ (candidates q 1).length = 1 ∧
      solve 1 q = some true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem prunes_both_pairs_and_refutes :
    let q := labeled (control false)
    measure q 1 = some 1 ∧ core q 1 = [0,1] ∧ (pool q).length = 2 ∧ (candidates q 1).length = 0 ∧
      solve 1 q = some false := by
  decide +kernel

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.HallProbe
