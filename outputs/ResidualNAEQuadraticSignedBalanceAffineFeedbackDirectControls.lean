import ResidualNAEQuadraticSignedBalanceAffineFeedbackDirect
import ResidualNAEQuadraticSignedBalanceAffineFeedbackControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.SignedBalanceAffineFeedbackDirect.Controls

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General
open ParityCore.SignedClique.BalanceExchange
set_option maxHeartbeats 28000000
set_option maxRecDepth 40000

def rows : List Coupling := AffineFeedback.Controls.bank.map (fun r=>(r.1.1,if r.1.2 then (r.2:Int) else -(r.2:Int)))
def overlap : Energy := (Budget.floor rows+12,rows)
def weighted := MassClosure.start (SignedCliqueDirect.encode overlap.2)

theorem overlap_floor : SignedCliqueDirect.target overlap=12 ∧ SignedCliqueAccount.scaledLower weighted=24 := by
  decide +kernel

theorem joint_rejection :
    SignedBalanceFeedback.inspect 3 weighted (SignedCliqueDirect.target overlap)=none ∧
    SignedBalanceAffineFeedback.inspect 3 weighted (SignedCliqueDirect.target overlap)=some false ∧
    decideDirect 3 overlap=some false := by decide +kernel

#print axioms overlap_floor
#print axioms joint_rejection

end CanonicalResidual.NAE.QuadraticStar.Batch.SignedBalanceAffineFeedbackDirect.Controls

