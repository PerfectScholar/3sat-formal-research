import ResidualNAEQuadraticSignedBalanceArticulationClosureNative
import ResidualNAEQuadraticSignedBalanceArticulationControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Articulation.Closure.Controls

open Constraint (Balances)
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def block (a b c d : Nat) : Balances :=
  [[(a,true),(b,true),(c,true),(d,true)],[(a,true),(b,true),(c,false),(d,false)]]

def chain : Balances := block 0 1 2 3++block 3 4 5 6++block 6 7 8 9

theorem globally_connected :
    (Components.pieces chain).length=1 ∧ RankTwo.reduce chain=none := by decide +kernel

theorem multiple_rounds :
    (advance (start chain)).length=2 ∧ (close chain).length=3 ∧
      (close chain).all (fun p=>p.length==2)=true := by decide +kernel

theorem chain_acceptance : solve 3 ([],chain)=some true := by decide +kernel

def cycle : Balances :=
  [[(0,true),(1,true)],[(1,true),(2,true)],[(2,true),(3,true)],[(3,true),(0,true)]]

theorem inseparable_control : findCut cycle=none ∧ close cycle=[cycle] := by decide +kernel

theorem boundary_rejection : solve 3 ([],Articulation.Controls.blocked)=some false := by decide +kernel

#print axioms globally_connected
#print axioms multiple_rounds
#print axioms chain_acceptance
#print axioms inseparable_control
#print axioms boundary_rejection

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Articulation.Closure.Controls
