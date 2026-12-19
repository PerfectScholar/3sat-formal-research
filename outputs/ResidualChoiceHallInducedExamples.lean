import ResidualChoiceHallInducedNative

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.HallProbe.Induced

open ConflictTransversal.ClassRelaxation Cslib.Logic.PL

private def control (same : Bool) : CNF Nat :=
  [[(0,true)],[(0,same)],[(0,!same),(1,true)],[(1,true),(2,true)],[(1,false),(3,true)]]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem controls_delete_three_rows_and_keep_deficit :
    let yes := trim (labeled (control true))
    let no := trim (labeled (control false))
    yes.1.1 = [[(0,0)],[(1,0)]] ∧ no.1.1 = yes.1.1 ∧
      measure yes 1 = some 1 ∧ measure no 1 = some 1 ∧
      fullCore yes = [0,1] ∧ fullCore no = [0,1] := by
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem controls_keep_opposite_answers :
    solveTrim 1 (labeled (control true)) = some true ∧ solveTrim 1 (labeled (control false)) = some false := by
  decide +kernel

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.HallProbe.Induced
