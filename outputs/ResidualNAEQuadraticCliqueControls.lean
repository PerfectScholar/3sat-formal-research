import ResidualNAEQuadraticCliqueEntry
import ResidualNAEQuadraticCliquePackingBarrier

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance

set_option maxHeartbeats 7000000
set_option maxRecDepth 22000

def seven (t : Int) : Energy := (t, uniform (List.range 7) 1)

theorem seven_credit_gap {allocation : Finset (Finset Key)} {price : Finset Key → ℚ}
    (valid : ∀ s ∈ allocation, s ⊆ distinctOrdered (List.range 7) ∧ Frustrated s)
    (nonnegative : ∀ s ∈ allocation, 0 ≤ price s)
    (budget : ∀ r ∈ distinctOrdered (List.range 7), load allocation price r ≤ 2) :
    (Budget.floor (seven (-5)).2 : ℚ) + charge allocation price ≤ -7 ∧
      minimum 1 7 - Budget.floor (seven (-5)).2 = 18 := by
  have cap := seven_ceiling valid nonnegative budget
  have floor : Budget.floor (seven (-5)).2 = -21 := by decide +kernel
  rw [floor]
  constructor
  · norm_num
    linarith
  · decide

private def replay (t : Int) :=
  ((seven t).2.length, Budget.floor (seven t).2, PaidCore.run (seven t), run (seven t))

#eval (replay (-5), replay (-3))

theorem seven_matched_replay :
    PaidCore.run (seven (-5)) = none ∧ PaidCore.run (seven (-3)) = none ∧
      fast (seven (-5)) = some false ∧ fast (seven (-3)) = some true ∧
      run (seven (-5)) = some false ∧ run (seven (-3)) = some true := by
  decide +kernel

theorem missing_edge_declines : fast (-5, (seven (-5)).2.drop 1) = none := by
  decide +kernel

#print axioms seven_credit_gap
#print axioms seven_matched_replay
#print axioms missing_edge_declines

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance
