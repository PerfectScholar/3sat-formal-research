import ResidualChoiceReservationRankNative

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.ReservationRank

open ConflictTransversal.ClassRelaxation Cslib.Logic.PL

private def oneImpossible : CNF Nat :=
  [[(3,false),(1,true),(0,true)],[(3,false),(1,false),(0,false)],[(3,true)],[(0,true),(1,true)]]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem full_core_loses_one_candidate :
    let q := labeled oneImpossible
    measure q 1 = some 1 ∧ HallProbe.fullCore q = [0,1,2,3] ∧
      (HallProbe.candidates q 1).length = 3 ∧ (viable q 1).length = 2 ∧ solveTrimmed 1 q = some true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem separated_candidates_pass_individually_and_fail_jointly :
    let q := labeled ([[(0,true)],[(0,true),(2,true)],[(1,true)],[(1,true),(2,false)],
      [(0,false),(1,false)]] : CNF Nat)
    measure q 2 = some 2 ∧ HallProbe.fullCore q = [0,1,2,3,4] ∧
      (HallProbe.candidates q 2).length = 2 ∧ (viable q 2).length = 2 ∧ clean (viable q 2) = true ∧
      testPlan q (viable q 2) = false ∧ solveTrimmed 2 q = some false := by
  decide +kernel

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.ReservationRank
