import ResidualNAEQuadraticSignedBalanceBoundaryProjection
import ResidualNAEQuadraticSignedBalanceBoundarySearchControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.BoundaryProjection.Controls

open Constraint (Balances)
open BoundarySearch.Controls (row left right global)
set_option maxHeartbeats 18000000
set_option maxRecDepth 35000

theorem contraction_decisions :
    localQuery 3 (0,1) left false=some true ∧ localQuery 3 (0,1) left true=some false ∧
      localQuery 3 (0,1) right false=some false ∧ localQuery 3 (0,1) right true=some true := by decide +kernel

theorem parity_summaries :
    summarize 3 (0,1) left=some [ModFour.pinRow ((0,1),false)] ∧
      summarize 3 (0,1) right=some [ModFour.pinRow ((0,1),true)] := by decide +kernel

theorem incompatible_rewrite :
    ((rewriteAt 3 (0,1) global).map List.length)=some 2 ∧
      ModFour.pinRow ((0,1),false)∈(rewriteAt 3 (0,1) global).getD [] ∧
      ModFour.pinRow ((0,1),true)∈(rewriteAt 3 (0,1) global).getD [] := by decide +kernel

def free : Balances := [BoundarySearch.Controls.row [0,1,8,9] [1,1,1,1]]

theorem free_removed : summarize 3 (0,1) free=some [] := by decide +kernel

theorem compatible_rewrite : rewriteAt 3 (0,1) (left++free)=some [ModFour.pinRow ((0,1),false)] := by
  decide +kernel

theorem unresolved_preserved (p : Key) (rs : Balances) (h : localQuery 3 p rs false=none) :
    summarize 3 p rs=some rs := by simp [summarize,h]

#print axioms contraction_decisions
#print axioms parity_summaries
#print axioms incompatible_rewrite
#print axioms free_removed
#print axioms compatible_rewrite
#print axioms unresolved_preserved

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.BoundaryProjection.Controls
