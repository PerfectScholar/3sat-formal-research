import ResidualCyclicWindowMixedBoundary
import ResidualCyclicWindowLogBoundaryControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CommonNeighbors

set_option maxRecDepth 26000
set_option maxHeartbeats 68000000

private def crossed : Formula :=
  [(0,true),(4,true),(2,true)] :: [(8,true),(12,true),(10,true)] :: circulant 21

theorem crossed_forces_four : mandatoryScope crossed = [0,4,8,12] := by decide

private theorem old_core_preserved : (forcedSplit crossed).2.2 = crossed := by decide
private theorem new_core_restored : (mixedJob crossed).2.2 = circulant 21 := by decide

theorem crossed_word_plan :
    wordPlan (mixedJob crossed) [false,false,false,false] =
      [[(0,false),(4,false),(8,false),(12,false),(2,true),(10,true)]] := by decide

private theorem crossed_old_cycle_declines : cycleProbe crossed = none := by
  let neighbors := [1,2,3,4,18,19,20]
  have adjacency : neighbors.all (adjacent crossed 0) = true := by decide
  exact cycleProbe_many_neighbors (xs := neighbors) (u := 0) (by decide) (by decide) (List.all_eq_true.mp adjacency)

theorem crossed_old_boundary_declines : logBoundaryProbe crossed = none := by
  cases verdict : logBoundaryProbe crossed with
  | none => rfl
  | some b =>
    obtain ⟨_,result⟩ := (logBoundaryProbe_scope crossed).mp ⟨b,verdict⟩
    rcases result with empty | ⟨answer,covered⟩
    · have live : (admissible crossed (forcedSplit crossed)).isEmpty = false := by decide
      simp [live] at empty
    · rw [old_core_preserved,crossed_old_cycle_declines] at covered
      cases covered

theorem crossed_strict_gain : degreeProbe crossed = none ∧ mixedProbe crossed = some true := by
  constructor
  · rw [degreeProbe_agrees]
    exact many_forced_scopes_impossible (by decide)
  · have layout : Layout 21 (Function.Embedding.refl Nat) (mixedJob crossed).2.2 := by
      rw [new_core_restored]
      exact layout_of_presentation (by decide) (presented_unchanged _)
    obtain ⟨b,found⟩ := mixedProbe_layout_total (by decide) (by decide) layout
    have sat : crossed.Satisfiable := ⟨fun v => v%4 == 1 || v%4 == 2,by decide⟩
    rw [← (mixedProbe_exact found).mpr sat]
    exact found

private def conflictingCrossed : Formula :=
  (states.map (fun s => [(0,s.1),(4,s.2.1),(2,s.2.2)])) ++
    ([(8,true),(12,true),(10,true)] :: circulant 21)

theorem crossed_opposing_units_reject :
    mixedPlans conflictingCrossed (mixedJob conflictingCrossed) = [] ∧
      mixedProbe conflictingCrossed = some false := by decide

#print axioms crossed_forces_four
#print axioms crossed_word_plan
#print axioms crossed_old_boundary_declines
#print axioms crossed_strict_gain
#print axioms crossed_opposing_units_reject

end CanonicalResidual.SettledCutBarriers.CyclicWindow
