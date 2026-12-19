import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierDominance
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSearchExamples

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Dominance

open Merge (Edges)

set_option maxHeartbeats 1000000

private def control : Query := ([(2,3,4),(5,2,3)],0,1)
private def firstRow : Clause := ((2,3),(2,4))
private def lastRow : Clause := ((2,5),(3,5))
private def pins : Ports.Ends := (0,1)

attribute [local irreducible] project layer separated

theorem split_minimal : minimal [[(2,3)],[]] = [[]] := rfl

theorem incomparable_choice_pair : minimal [[(2,3)],[(2,4)]] = [[(2,3)],[(2,4)]] := rfl

private theorem improved (s : List Nat × Clauses) (gs : List Edges) (hit : gs.length ≤ 1)
    (c : Clause) (cs : Clauses) (past : List Nat) (frame : s = (past,c::cs)) :
    (reducedTick minimal 1 pins (s,some gs)).2 =
      limit 1 (minimal (layer pins (boundary pins (seenNext past c) (names cs)) c gs)) := by
  subst s
  unfold reducedTick reduceStore
  rw [next_full_layer hit]
  rfl

theorem split_decided_at_one : Frontier.solve 1 control = none ∧ solve 1 control = some true := by
  obtain ⟨init,first,last⟩ := split_replay
  let s₁ : State := ((seenNext [0,1] firstRow,[lastRow]),some [[]])
  have initialEq : initial 1 (snapshot control) = (([0,1],[firstRow,lastRow]),some [[]]) := init
  have firstEq :
      layer pins (boundary pins (seenNext [0,1] firstRow) (names [lastRow])) firstRow [[]] = [[(2,3)],[]] := first
  have lastEq (seen : List Nat) :
      layer pins (boundary pins seen (names [])) lastRow [[]] = [[]] := last seen
  have s₁_exact : reducedTick minimal 1 pins (initial 1 (snapshot control)) = s₁ := by
    rw [initialEq]
    apply Prod.ext
    · rfl
    · change (reducedTick minimal 1 pins (([0,1],[firstRow,lastRow]),some [[]])).2 = some [[]]
      rw [improved _ _ (by decide) firstRow [lastRow] [0,1] rfl,firstEq,split_minimal]
      rfl
  have final : (reducedTick minimal 1 pins s₁).2 = some [[]] := by
    unfold s₁
    rw [improved _ _ (by decide) lastRow [] (seenNext [0,1] firstRow) rfl,lastEq]
    rfl
  constructor
  · exact frontier_sample_results.2
  · unfold solve reducedSolve
    change (reducedTick minimal 1 pins (reducedTick minimal 1 pins (initial 1 (snapshot control)))).2.map _ =
      some true
    rw [s₁_exact,final]
    rfl

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Dominance
