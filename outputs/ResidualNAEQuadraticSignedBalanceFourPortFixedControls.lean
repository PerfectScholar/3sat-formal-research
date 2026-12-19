import ResidualNAEQuadraticSignedBalanceFourPortFixed
import ResidualNAEQuadraticSignedBalanceFourPortAggregateControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.FourPortProjection.Search.Fixed.Controls

open Aggregate.Controls (repeated boundary incompatible)

set_option maxHeartbeats 35000000
set_option maxRecDepth 45000

theorem prior_stuck : TripleProjection.Search.Fixed.jointPlan 3 repeated=none := by decide +kernel

theorem fresh_label :
    Aggregate.rewriteAt 3 boundary repeated=some [[(0,true),(1,true),(2,true),(3,true),(7,true)]] := by decide +kernel

theorem automatic_compression :
    (jointPlan 3 repeated).map (fun out=>out.map List.length)=some (some 1) := by decide +kernel

theorem automatic_decision :
    BoundaryProjection.Closure.decidePending 3 (closeBanks (jointPlan 3) repeated)=some true := by decide +kernel

#print axioms prior_stuck
#print axioms fresh_label
#print axioms automatic_compression
#print axioms automatic_decision

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.FourPortProjection.Search.Fixed.Controls
