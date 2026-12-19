import ResidualCyclicWindowLogBoundary
import ResidualCyclicWindowDegreeGuidanceControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CommonNeighbors

set_option maxRecDepth 26000
set_option maxHeartbeats 68000000

theorem separate_boundary_tables :
    (boundedWords separateChords (mandatoryScope separateChords)).length = 64 ∧
      (admissible separateChords (forcedSplit separateChords)).length = 49 := by
  decide

private theorem separate_core : (forcedSplit separateChords).2.2 = circulant 21 := by
  decide

theorem separate_scope_strict_gain :
    degreeProbe separateChords = none ∧ logBoundaryProbe separateChords = some true := by
  constructor
  · rw [degreeProbe_agrees]
    exact separate_chords_excluded.1
  · have layout : Layout 21 (Function.Embedding.refl Nat) (forcedSplit separateChords).2.2 := by
      rw [separate_core]
      exact layout_of_presentation (by decide) (presented_unchanged _)
    have short : (mandatoryScope separateChords).length ≤ logLimit separateChords := by decide
    obtain ⟨b,found⟩ := logBoundaryProbe_layout_total short layout
    have sat : separateChords.Satisfiable := ⟨fun v => v%4 == 1 || v%4 == 2,by decide⟩
    rw [← (logBoundaryProbe_exact found).mpr sat]
    exact found

private def conflictingHub : Formula :=
  [(100,true)] :: [(100,false)] :: (List.range 9).map (fun i => [(100,true),(i,false)])

theorem contradictory_group_before_cyclic_search :
    cycleProbe (forcedSplit conflictingHub).2.2 = none ∧ logBoundaryProbe conflictingHub = some false := by
  have remains : (List.range 9).all (adjacent (forcedSplit conflictingHub).2.2 100) = true := by decide
  exact ⟨cycleProbe_many_neighbors (xs := List.range 9) (u := 100)
    (by decide) List.nodup_range (List.all_eq_true.mp remains),by decide⟩

#print axioms separate_boundary_tables
#print axioms separate_scope_strict_gain
#print axioms contradictory_group_before_cyclic_search

end CanonicalResidual.SettledCutBarriers.CyclicWindow
