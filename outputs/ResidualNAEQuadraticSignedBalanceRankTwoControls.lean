import ResidualNAEQuadraticSignedBalanceRankTwo
import ResidualNAEQuadraticSignedBalanceJointReachControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.RankTwo.Controls

open Constraint (Balances)
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000

def r : Vertices := JointReach.Controls.first
def s : Vertices := JointReach.Controls.second

def unsatBank : Balances := [r,s,r++s,r++r,s++s,r++s++s]

theorem bank_compression : reduce unsatBank=some [r,s] := by decide +kernel

theorem bank_rejection : solve unsatBank=some false := by
  simp [solve,bank_compression,solveSmall,r,s,JointReach.Controls.joint_rejects]

def a : Vertices := [(1,true),(2,true)]
def b : Vertices := [(2,true),(3,false)]
def satBank : Balances := [a,b,a++b,a++a++b,b++b]

theorem sat_bank_compression : reduce satBank=some [a,b] := by decide +kernel

theorem sat_bank_acceptance : solve satBank=some true := by decide +kernel

def third : Vertices := [(4,true),(5,true)]
def higherRank : Balances := [a,b,third]

theorem higher_rank_pending : reduce higherRank=none ∧ solve higherRank=none := by decide +kernel

#print axioms bank_compression
#print axioms bank_rejection
#print axioms sat_bank_compression
#print axioms sat_bank_acceptance
#print axioms higher_rank_pending

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.RankTwo.Controls
