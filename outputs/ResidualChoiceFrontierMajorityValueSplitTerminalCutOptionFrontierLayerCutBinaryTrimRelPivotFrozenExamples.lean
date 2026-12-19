import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotFrozen
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotReplay
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotExamples

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Frozen

open SignedSharing (Form)
open Pivot (erase)
open Cslib.Logic.PL

set_option maxHeartbeats 1900000
set_option maxRecDepth 2500

def orderControl : Query := ([(1,2,3),(0,3,2),(5,2,1),(0,5,2),(3,2,1)],0,1)

theorem order_control_trim_stable : trim orderControl = orderControl := by
  rw [replay_trim_exact (n := 6) (by decide : scope 6 orderControl = true)]
  decide +kernel

theorem order_control_first_moves :
    eligible orderControl 3 = true ∧ eligible orderControl 5 = true := by
  constructor <;> rw [← replay_eligible_exact (n := 6) (by decide : scope 6 orderControl = true)] <;>
    decide +kernel

theorem third_then_second_empties :
    eligible (exterior orderControl 3) 2 = true ∧
      exterior (exterior orderControl 3) 2 = ([],0,1) := by
  refine ⟨?_,rfl⟩
  rw [← replay_eligible_exact (n := 6) (by decide : scope 6 (exterior orderControl 3) = true)]
  decide +kernel

theorem fifth_leaves_terminal_three :
    RelPivot.pick (exterior orderControl 5) = none ∧
      (exterior orderControl 5).1 = [(1,2,3),(0,3,2),(3,2,1)] := by
  refine ⟨?_,rfl⟩
  rw [replay_pick_exact (n := 6) (by decide : scope 6 (exterior orderControl 5) = true)]
  decide +kernel

theorem third_context_loses_unit :
    (∀ a : Nat → Bool,(seed (exterior orderControl 3)).eval a = true → a 2 = true) ∧
      ∃ a : Nat → Bool,(seed (exterior (exterior orderControl 5) 3)).eval a = true ∧ a 2 = false := by
  constructor
  · intro a known
    obtain ⟨hi,lo,facts⟩ := seed_reads known
    have rowA : (5,2,1) ∈ (exterior orderControl 3).1 := by decide
    have rowB : (0,5,2) ∈ (exterior orderControl 3).1 := by decide
    have reportA : Separator.GroundRows.rowReport (0,1) (5,2,1) = some [[(5,false),(2,true)]] := by decide
    have reportB : Separator.GroundRows.rowReport (0,1) (0,5,2) = some [[(5,true),(2,true)]] := by decide
    have aA := facts _ rowA _ reportA
    have aB := facts _ rowB _ reportB
    change a 0 = true at hi
    change a 1 = false at lo
    change a 5 = a 2 ∨ a 5 = a 1 at aA
    change a 0 = a 5 ∨ a 0 = a 2 at aB
    cases bit : a 5 <;> simp_all
  · exact ⟨fun v => v == 0,by decide,rfl⟩

theorem order_control_pinned : Pinned orderControl := by
  have last : Pinned (exterior (exterior orderControl 3) 2) := by
    rw [third_then_second_empties.2]
    exact ⟨fun v => v == 0,fun _ h => (List.not_mem_nil h).elim,rfl,rfl⟩
  exact (exterior_pinned order_control_first_moves.1).mp
    ((exterior_pinned third_then_second_empties.1).mp last)

theorem frozen_order_control_fixed : core orderControl = orderControl := by
  have stopped : pick (frame orderControl) orderControl.1 = none := by decide +kernel
  have closed := (pick_closed ..).mp stopped
  exact Prod.ext (core_identifies_terminal .here closed) rfl

private def star := stars true
private def lastRows : Form := [(3,5,5)]

private theorem direct_star : Reach (frame star) star.1 lastRows := by
  have free : 2 ∉ (frame star).2 := by decide
  have guard :
      guards (frame star) star.1 2 = true :=
    (unprotected_test_exact (q := star) (fun _ h => h) rfl free).trans equality_exterior_allows
  have live : 2 ∈ Pivot.names star.1 := by decide
  have reachable := Reach.remove (.here : Reach (frame star) star.1 star.1) live guard
  have shape : erase star.1 2 = lastRows := rfl
  exact shape ▸ reachable

private theorem star_leaf_steps :
    Reach (frame star) star.1 (erase star.1 4) ∧
      guards (frame star) (erase star.1 4) 6 = true := by
  let left := exterior star 4
  have four : eligible star 4 = true := by
    rw [← replay_eligible_exact (n := 7) (by decide : scope 7 star = true)]
    decide +kernel
  have guardFour : guards (frame star) star.1 4 = true :=
    (unprotected_test_exact (q := star) (fun _ h => h) rfl (by decide)).trans four
  have afterFour : Reach (frame star) star.1 left.1 :=
    Reach.remove (.here : Reach (frame star) star.1 star.1) (by decide) guardFour
  have six : eligible left 6 = true := by
    rw [← replay_eligible_exact (n := 7) (by decide : scope 7 left = true)]
    decide +kernel
  have guardSix : guards (frame star) left.1 6 = true :=
    (unprotected_test_exact (reachable_sublist afterFour).subset (reachable_frame afterFour) (by decide)).trans six
  exact ⟨afterFour,guardSix⟩

theorem two_star_schedules :
    Reach (frame star) star.1 lastRows ∧
      ∃ middle, middle ≠ lastRows ∧ Reach (frame star) star.1 middle ∧
        middle = erase star.1 4 ∧ lastRows = erase middle 6 ∧
        guards (frame star) middle 6 = true := by
  obtain ⟨first,second⟩ := star_leaf_steps
  exact ⟨direct_star,erase star.1 4,by decide,first,rfl,rfl,second⟩

theorem frozen_star_core : (core (stars true)).1 = [(3,5,5)] := by
  have stopped : pick (frame star) lastRows = none := by decide +kernel
  exact core_identifies_terminal direct_star ((pick_closed ..).mp stopped)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Frozen
