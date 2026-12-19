import ResidualSignedChoiceHallQuotientScan
import ResidualSignedChoiceHallGirthExample

namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient

open Cslib.Logic.PL

def shared : RowGraph := (12,[[0,9],[0,4],[1,8],[4,11],[5,7],[2,3],[6,10]])

def lowDelta : List (List Nat) := [[0,11],[4,9]]

def highDelta : List (List Nat) := [[5,8],[2,8]]

theorem sharp_assignment_splits :
    (onAssignment sharpTable lostModel).2.Perm (shared.2 ++ lowDelta) ∧
    (onAssignment sharpTable retainedModel).2.Perm (shared.2 ++ highDelta) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 5000000 in
theorem shared_groups : membershipTable shared (CyclicSupport.reachRows (graph shared)) =
    [(0,[0,4,9,11]),(1,[1,8]),(2,[2,3]),(3,[2,3]),(4,[0,4,9,11]),(5,[5,7]),
     (6,[6,10]),(7,[5,7]),(8,[1,8]),(9,[0,4,9,11]),(10,[6,10]),(11,[0,4,9,11])] := by
  decide +kernel

theorem five_stored_blocks : (summarize shared).2.1 =
    [(0,1,false),(1,1,false),(2,1,false),(5,1,false),(6,1,false)] := by
  simp only [summarize,shared_groups]
  decide +kernel

theorem projected_deltas : labelsOn (summarize shared).1 lowDelta = [[0],[0]] ∧
    labelsOn (summarize shared).1 highDelta = [[5,1],[2,1]] := by
  simp only [summarize,shared_groups]
  decide +kernel

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient
