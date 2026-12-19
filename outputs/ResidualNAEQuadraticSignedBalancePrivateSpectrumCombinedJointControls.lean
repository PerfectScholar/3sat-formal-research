import ResidualNAEQuadraticSignedBalancePrivateSpectrumCombinedJointNative
import ResidualNAEQuadraticSignedBalancePrivateSpectrumJointPairSearchControls
import ResidualNAEQuadraticSignedBalancePrivateSpectrumTallyShadowControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.CombinedJoint.Controls

open Direction (TallyRow TallyState)
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000

theorem newly_decided_conflict : TallyShadow.solve 10 (run 10 JointPair.Search.Controls.conflict)=some false := by decide +kernel

theorem newly_decided_consistent : TallyShadow.solve 10 (run 10 JointPair.Search.Controls.consistent)=some true := by decide +kernel

def weights (n : Nat) : Vertices := [(0,true)]++List.replicate 2 (1,true)++List.replicate 3 (2,true)++List.replicate n (3,true)
def ordinary : Vertices := [(0,true),(1,true),(2,true),(3,true)]

theorem original_weighted_unsat : solveBank ([],[ordinary,weights 6])=some false := by decide +kernel

theorem original_weighted_sat : solveBank ([],[ordinary,weights 4])=some true := by decide +kernel

theorem rejects_parity_conflict_after_closure :
    TallyShadow.solve 16 (run 16 TallyShadow.Controls.conflict)=some false := by decide +kernel

theorem fano_still_fixed : step 3 Combined.Controls.fanoState=Combined.Controls.fanoState := by decide +kernel

#print axioms newly_decided_conflict
#print axioms newly_decided_consistent
#print axioms original_weighted_unsat
#print axioms original_weighted_sat
#print axioms rejects_parity_conflict_after_closure
#print axioms fano_still_fixed

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.CombinedJoint.Controls
