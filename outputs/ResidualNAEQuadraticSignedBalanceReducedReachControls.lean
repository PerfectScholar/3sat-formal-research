import ResidualNAEQuadraticSignedBalanceReducedReach
import ResidualNAEQuadraticSignedBalanceRankTwoControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.ReducedReach.Controls

open Constraint (Balances)
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def evenRow : Vertices := [(0,true),(1,true)]
def badMixed : Feedback.State :=
  ([],[evenRow,evenRow++evenRow,evenRow++evenRow++evenRow,JointReach.Controls.oddB])
def goodMixed : Feedback.State :=
  ([],[evenRow,evenRow++evenRow,evenRow++evenRow++evenRow,JointReach.Controls.oddA])

theorem mixed_compressed :
    reduceEven (Gram.rows badMixed)=[evenRow,JointReach.Controls.oddB] ∧
    reduceEven (Gram.rows goodMixed)=[evenRow,JointReach.Controls.oddA] := by decide +kernel

theorem mixed_decisions : solve 3 badMixed=some false ∧ solve 3 goodMixed=some true := by decide +kernel

def higher : Feedback.State :=
  ([],[JointReach.Controls.first,JointReach.Controls.second,[(8,true),(9,true)]])

theorem higher_escapes_rank : RankTwo.reduce (Gram.rows higher)=none := by decide +kernel

theorem higher_pair_rejection :
    PrimitiveModFour.consistent higher=true ∧ localLive (Gram.rows higher)=false ∧ solve 3 higher=some false := by
  decide +kernel

#print axioms mixed_compressed
#print axioms mixed_decisions
#print axioms higher_escapes_rank
#print axioms higher_pair_rejection

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.ReducedReach.Controls
