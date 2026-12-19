import ResidualNAEQuadraticSignedBalanceFeedbackDirect
import ResidualNAEQuadraticSignedBalanceParityClosureControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.SignedBalanceFeedbackDirect.Controls

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General
open ParityCore.SignedClique.BalanceExchange
set_option maxHeartbeats 28000000
set_option maxRecDepth 40000

def rows : List Coupling := Feedback.Controls.bank.map (fun r=>(r.1.1,if r.1.2 then (r.2:Int) else -(r.2:Int)))

def overlap : Energy := (Budget.floor rows+8,rows)

def weighted := MassClosure.start (SignedCliqueDirect.encode overlap.2)

theorem overlap_floor : SignedCliqueDirect.target overlap=8 ∧ SignedCliqueAccount.scaledLower weighted=16 := by
  decide +kernel

theorem overlap_rejection :
    SignedBalanceFeedback.inspect 3 weighted (SignedCliqueDirect.target overlap)=some false ∧
    decideDirect 3 overlap=some false := by decide +kernel

def triviallyYes : Energy := (5,[((1,2),-2),((2,2),7)])

theorem signed_accept : decideDirect 3 triviallyYes=some true := by decide +kernel

#print axioms overlap_floor
#print axioms overlap_rejection
#print axioms signed_accept

end CanonicalResidual.NAE.QuadraticStar.Batch.SignedBalanceFeedbackDirect.Controls

