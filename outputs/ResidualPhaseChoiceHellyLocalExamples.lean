import ResidualPhaseChoiceHellyLocalCNF
import ResidualChoiceWidthTwoExamples

namespace CanonicalResidual.FourCube.RecursiveSeparator.GuardPairs.LocalHellyExamples

open Cslib.Logic.PL ProjectionWidth
open ChoicePair.WidthGraph.Examples (sampleRows sampleSubdivision sample_setup sample_subdivision_neg)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem subdivision_residual_solved :
    let remaining := ChoicePair.sweep (ChoicePair.start sampleSubdivision sampleRows)
    (ChoiceHelly.Local.pick remaining).map Prod.snd = some 0 ∧
      ChoiceHelly.Local.finish remaining = some false := by
  decide +kernel

theorem subdivision_compact_solved :
    ChoiceHelly.Local.run sampleSubdivision sampleRows = some false := by
  have openTable : BinaryAffine.blocked sampleSubdivision [] = false := by decide +kernel
  simpa [ChoiceHelly.Local.run,openTable] using subdivision_residual_solved.2

theorem raw_subdivision_solved :
    decideWithLocalHelly 0 (sampleSubdivision ++ sampleRows) = some true := by
  apply decideWithLocalHelly_of_run (b := false)
  obtain ⟨sameRows,sameTable⟩ := sample_setup sampleSubdivision sample_subdivision_neg
  rw [sameRows]
  have same := ChoiceHelly.Local.run_congr (alphabet := sampleRows.flatten)
    (fun r hr _ hl => List.mem_flatten.mpr ⟨r,hr,hl⟩) (fun pins _ inside => sameTable pins inside)
  exact same.trans subdivision_compact_solved

def gateTable : CNF Nat :=
  [Cycle.deny 0 3,Cycle.deny 1 6,Cycle.deny 2 9,
    Cycle.deny 5 8,Cycle.deny 5 11,Cycle.deny 8 11]

def gateRows : CNF Nat := DepthExamples.guards 4

def gateState : ChoicePair.State := ChoicePair.start gateTable gateRows

def gatePivot : ChoicePair.Domain := (DepthExamples.triple 0,0)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem gate_different_common_witnesses :
    let a : ChoicePair.Choice := (1,(3,true))
    let b : ChoicePair.Choice := (2,(6,true))
    let c : ChoicePair.Choice := (3,(9,true))
    ChoicePair.pick gateState = none ∧
    ChoiceHelly.Local.keptPair gateState.2 gatePivot a b = true ∧
    ChoiceHelly.Local.keptPair gateState.2 gatePivot a c = true ∧
    ChoiceHelly.Local.keptPair gateState.2 gatePivot b c = true ∧
    ChoiceHelly.commonThree gateState.2 gatePivot a b c = false ∧
    ChoiceHelly.Local.badLocal gateState gatePivot = true := by
  decide +kernel

theorem gate_pivot_refused : ChoiceHelly.Local.eligible gateState gatePivot = false := by
  have fails : ChoiceHelly.Local.badLocal gateState gatePivot = true :=
    gate_different_common_witnesses.2.2.2.2.2
  simp [ChoiceHelly.Local.eligible,fails]

end CanonicalResidual.FourCube.RecursiveSeparator.GuardPairs.LocalHellyExamples
