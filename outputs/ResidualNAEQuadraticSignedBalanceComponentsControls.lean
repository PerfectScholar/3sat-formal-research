import ResidualNAEQuadraticSignedBalanceComponents
import ResidualNAEQuadraticSignedBalancePackingLower
import ResidualNAEQuadraticSignedBalanceRankTwoControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Components.Controls

open Constraint (Balances)
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000

def independent : Balances := (List.range 8).map PackingLower.literalPair

theorem independent_high_rank : RankTwo.reduce independent=none := by decide +kernel

theorem independent_components :
    (pieces (prepare independent)).length=8 ∧
    (pieces (prepare independent)).all (fun p=>p.length==1)=true := by decide +kernel

theorem independent_acceptance : solve 3 ([],independent)=some true := by decide +kernel

def falseBridge : Balances :=
  (List.range 3).map (fun i=>PackingLower.literalPair i++[(99,true),(99,false)])

theorem bridge_eliminated :
    (pieces falseBridge).length=1 ∧ (pieces (prepare falseBridge)).length=3 := by decide +kernel

theorem bridge_acceptance : solve 3 ([],falseBridge)=some true := by decide +kernel

def shift (d : Nat) (r : Vertices) : Vertices := r.map (fun l=>(l.1+d,l.2))
def combined : Balances :=
  RankTwo.Controls.satBank++(RankTwo.Controls.unsatBank.map (shift 100))

theorem combined_components : (pieces (prepare combined)).length=2 := by decide +kernel

theorem combined_rejection : solve 3 ([],combined)=some false := by decide +kernel

#print axioms independent_high_rank
#print axioms independent_components
#print axioms independent_acceptance
#print axioms bridge_eliminated
#print axioms bridge_acceptance
#print axioms combined_components
#print axioms combined_rejection

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Components.Controls
