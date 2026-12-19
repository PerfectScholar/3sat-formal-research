import ResidualNAEQuadraticSignedBalanceTripleProjectionFixedNative
import ResidualNAEQuadraticSignedBalanceTripleProjectionControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.TripleProjection.Search.Fixed.Controls

open TripleProjection.Controls (incompatible compatible)
set_option maxHeartbeats 25000000
set_option maxRecDepth 35000

theorem pair_stuck : BoundaryProjection.Closure.plan 3 incompatible=none := by decide +kernel

theorem automatic_reduction :
    (jointPlan 3 incompatible).map (fun out=>out.map List.length)=some (some 4) := by decide +kernel

theorem automatic_incompatible :
    BoundaryProjection.Closure.decidePending 3 (close (jointPlan 3) incompatible)=some false := by decide +kernel

theorem automatic_compatible :
    BoundaryProjection.Closure.decidePending 3 (close (jointPlan 3) compatible)=some true := by decide +kernel

#print axioms pair_stuck
#print axioms automatic_reduction
#print axioms automatic_incompatible
#print axioms automatic_compatible

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.TripleProjection.Search.Fixed.Controls
