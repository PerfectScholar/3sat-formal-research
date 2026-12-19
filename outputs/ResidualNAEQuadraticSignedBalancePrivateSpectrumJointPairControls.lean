import ResidualNAEQuadraticSignedBalancePrivateSpectrumJointPairNative
import ResidualNAEQuadraticSignedBalancePrivateSpectrumBundleControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointPair.Controls

open Direction (TallyRow)
set_option maxHeartbeats 16000000
set_option maxRecDepth 30000

def first : TallyRow := ([(0,1),(1,1),(2,1),(3,1)],[0])
def second : TallyRow := ([(0,1),(1,1),(2,1),(3,-1)],[0])
def outside : List Nat := [0,1]
def key : Gram.Vector := [(0,1),(1,1)]

theorem previous_rejects : Bundle.reduce 4 outside [first,second]=none := by decide +kernel
theorem joint_contradiction : reduce 4 outside first second=some (key,[]) := by decide +kernel

theorem restricted_public_values : reduce 4 outside first (second.1,[2])=some (key,[0,2]) := by decide +kernel

theorem all_hidden_pair : (reduce 4 [] Bundle.Controls.sumRow Bundle.Controls.diffRow).map
    (fun r=>r.1.isEmpty && r.2.contains 0)=some true := by decide +kernel

theorem rejects_distinct_public : reduce 4 [0,1] ([(0,1),(1,1)],[0]) ([(0,1),(1,-1)],[0])=none := by decide +kernel

#print axioms previous_rejects
#print axioms joint_contradiction
#print axioms restricted_public_values
#print axioms all_hidden_pair
#print axioms rejects_distinct_public

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointPair.Controls
