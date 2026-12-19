import ResidualCyclicWindowDegreeGuidance
import ResidualCyclicWindowSupportGroupControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CommonNeighbors

set_option maxRecDepth 25000
set_option maxHeartbeats 42000000

theorem packed_forced_scope :
    (scopeKeys packedWitness.distinctVars).length = 4913 ∧ degreeKeys packedWitness = [(0,6,10)] := by
  constructor
  · change (completeScopes packedWitness.distinctVars []).length = 4913
    have names : packedWitness.distinctVars.length = 17 := by decide
    simp only [completeScopes_count,List.length_nil,names]
  · decide

theorem packed_degree_answer : degreeProbe packedWitness = some true := by
  rw [degreeProbe_agrees]
  exact grouped_chord_strict_gain

def separateChords : Formula :=
  [(0,true),(6,true),(10,false)] :: [(2,true),(8,false),(12,true)] :: circulant 21

theorem separate_chords_have_six_forced :
    ((highDegrees separateChords).map Prod.fst) = [0,6,10,2,8,12] := by decide

theorem separate_chords_excluded : groupProbe separateChords = none ∧ degreeKeys separateChords = [] := by
  exact ⟨many_forced_scopes_impossible (by decide),by decide⟩

private def nineNeighbors : Formula :=
  (List.range 9).map (fun i => [(100,true),(i,false)])

theorem single_high_name_excluded :
    ((highDegrees nineNeighbors).map Prod.fst) = [100] ∧
      groupProbe nineNeighbors = none ∧ degreeKeys nineNeighbors = [] := by
  exact ⟨by decide,excessive_degree_impossible (u := 100) (by decide) (by decide),by decide⟩

#print axioms packed_forced_scope
#print axioms packed_degree_answer
#print axioms separate_chords_have_six_forced
#print axioms separate_chords_excluded
#print axioms single_high_name_excluded

end CanonicalResidual.SettledCutBarriers.CyclicWindow
