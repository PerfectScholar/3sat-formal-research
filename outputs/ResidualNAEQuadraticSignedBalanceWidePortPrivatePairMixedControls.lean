import ResidualNAEQuadraticSignedBalanceWidePortPrivatePairMixedNative
import ResidualNAEQuadraticSignedBalanceWidePortPrivatePairExtractControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.ParityRow.PrivatePairs.Extract.Mixed.Controls

open Extract.Controls (permuted other mixed)
set_option maxHeartbeats 12000000
set_option maxRecDepth 25000

theorem compatible : solveMixed 3 mixed=some true := by decide +kernel

def conflict : State := ([⟨[1,2,3,4],true⟩],[permuted,Extract.Controls.other])

theorem affine_conflict : solveMixed 3 conflict=some false := by decide +kernel

def four : Vertices := [(0,true),(1,true),(2,true),(3,true)]

theorem retained_shadow : exactGate ([AffineProjection.row four],[four])=true := by decide +kernel

theorem unresolved_gate : exactGate ([⟨[0,1,2,3],false⟩],
    [[(0,true),(1,true),(2,true)],[(1,true),(2,true),(3,true)]])=false := by decide +kernel

#print axioms compatible
#print axioms affine_conflict
#print axioms retained_shadow
#print axioms unresolved_gate

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.ParityRow.PrivatePairs.Extract.Mixed.Controls
