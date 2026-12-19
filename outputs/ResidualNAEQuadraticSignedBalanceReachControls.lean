import ResidualNAEQuadraticSignedBalanceReach
import ResidualNAEQuadraticSignedBalancePrimitiveModFourNative
import ResidualNAEQuadraticSignedBalanceIntegerPairBarrier

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Reach.Controls

set_option maxHeartbeats 5000000
set_option maxRecDepth 22000

def barrierRow : Vertices :=
  ([0,1,2,3].flatMap fun v=>List.replicate 3 (v,true))++List.replicate 2 (4,true)

theorem barrier_weights : magnitudes (Gram.vector barrierRow)=[3,3,3,3,2] := by decide +kernel

theorem barrier_rejection :
    ModFour.consistent ([],[barrierRow])=true ∧
    PrimitiveModFour.consistent ([],[barrierRow])=true ∧ decideRow barrierRow=false := by decide +kernel

theorem barrier_infeasible : ¬∃ a : Nat→Bool,|tally a barrierRow|≤1 := by
  intro fit
  have yes := (decide_row_exact barrierRow).mpr fit
  rw [barrier_rejection.2.2] at yes
  contradiction

def mixedRow : Vertices := [(67108864,true),(67108864,true),(67108864,false),(8,false),(9,true)]

theorem mixed_acceptance : decideRow mixedRow=true := by decide +kernel

#print axioms barrier_weights
#print axioms barrier_rejection
#print axioms barrier_infeasible
#print axioms mixed_acceptance

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Reach.Controls
