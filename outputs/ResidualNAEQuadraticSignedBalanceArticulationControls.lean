import ResidualNAEQuadraticSignedBalanceArticulationDecision
import ResidualNAEQuadraticSignedBalanceComponentsControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Articulation.Controls

open Constraint (Balances)
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000

def left : Balances := [[(0,true),(1,true)],[(1,true),(2,true)]]
def right : Balances := [[(0,true),(3,false)],[(3,true),(4,true)]]
def connected : Balances := left++right

theorem connected_high_rank : RankTwo.reduce connected=none ∧ (Components.pieces connected).length=1 := by decide +kernel

theorem pivot_split :
    (splitAt 0 connected).length=2 ∧ (splitAt 0 connected).all (fun p=>p.length==2)=true := by decide +kernel

theorem pivot_acceptance : decideSplit 3 0 connected=some true := by decide +kernel

def blocked : Balances := [(0,true),(0,true)]::connected

theorem boundary_retained :
    [(0,true),(0,true)]∈(boundaryRows 0 blocked) ∧ (splitAt 0 blocked).length=3 := by decide +kernel

theorem boundary_rejection : decideSplit 3 0 blocked=some false := by decide +kernel

#print axioms connected_high_rank
#print axioms pivot_split
#print axioms pivot_acceptance
#print axioms boundary_retained
#print axioms boundary_rejection

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Articulation.Controls
