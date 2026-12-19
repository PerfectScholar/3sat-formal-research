import ResidualNAEQuadraticSignedBalanceBoundaryAgreement

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.BoundaryAgreement.Controls

open Constraint (Balances)
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000

def left : Balances := [[(0,true),(2,true)],[(2,true),(1,false)]]
def right : Balances := [[(0,true),(3,true)],[(3,true),(1,true)]]
def blocks : List Balances := [left,right]
def global : Balances := left++right

theorem valid : Valid global blocks [0,1] := by
  constructor
  · intro r
    simp [global,blocks,List.mem_append]
  · intro p pm q qm x xp xq off
    simp [blocks] at pm qm
    rcases pm with rfl|rfl <;> rcases qm with rfl|rfl
    · rfl
    · simp [support,left,right] at xp xq off
      omega
    · simp [support,left,right] at xp xq off
      omega
    · rfl

theorem separately_live :
    ReducedReach.solve 3 ([],left)=some true ∧ ReducedReach.solve 3 ([],right)=some true := by decide +kernel

theorem incompatible_masks :
    relationQuery 3 0 1 false blocks=some false ∧ relationQuery 3 0 1 true blocks=some false := by decide +kernel

theorem combined_rejection : decideTwo 3 0 1 blocks=some false := by decide +kernel

#print axioms valid
#print axioms separately_live
#print axioms incompatible_masks
#print axioms combined_rejection

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.BoundaryAgreement.Controls
