import ResidualBorrowedCoverBranchClosureSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 0

private def optionJob (name row key : Nat) : Job := (name,rowKey row,rowKey key)

def stagedRows : List Clause' := [rowKey 0,rowKey 1,rowKey 2,rowKey 3,rowKey 4]

def stagedJobs : List Job :=
  [optionJob 1 0 1,optionJob 2 0 1,optionJob 3 1 4,optionJob 4 1 0,
   optionJob 5 2 3,optionJob 6 2 3,optionJob 7 3 2,optionJob 8 3 2,
   optionJob 9 4 4,optionJob 10 4 4]

def stagedTable : Rows :=
  [[(1,false),(8,false)],[(2,false),(9,false)],[(5,false),(10,false)],[(7,false),(9,false)]]

private abbrev staged : Request := ((stagedTable,5),stagedJobs)
private abbrev candidates := seed staged
private abbrev waveOne := advance staged candidates candidates
private abbrev waveTable := working stagedTable candidates waveOne

private theorem staged_scope : InScope stagedRows stagedJobs := by
  intro a ha
  simp only [stagedJobs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [stagedRows,leftKey,optionJob]

theorem second_wave_changes_a_pair :
    (8,9) ∉ waveOne ∧ (6,9) ∈ waveOne ∧
      (6,9) ∉ advance staged candidates waveOne := by
  have earlier : learnable ((working stagedTable candidates candidates,5),stagedJobs) (8,9) = true := by
    rw [working_start]
    decide +kernel
  have later : learnable ((working stagedTable candidates candidates,5),stagedJobs) (6,9) = false := by
    rw [working_start]
    decide +kernel
  have firstGone : (8,9) ∉ waveOne := by
    intro still
    have gate := (List.mem_filter.mp still).2
    simp [earlier] at gate
  have firstKept : (6,9) ∈ waveOne :=
    List.mem_filter.mpr ⟨by decide +kernel,by simp [later]⟩
  have firstClause : deny (8,9) ∈ waveTable :=
    List.mem_append_right _ (List.mem_map.mpr
      ⟨(8,9),learned_iff.mpr ⟨by decide +kernel,firstGone⟩,rfl⟩)
  have contained : stagedTable ++ [deny (8,9)] ⊆ waveTable := by
    intro r hr
    rcases List.mem_append.mp hr with original | extra
    · exact List.mem_append_left _ original
    · exact (List.mem_singleton.mp extra).symm ▸ firstClause
  have failed : reaches stagedRows.length
      (conditioned (stagedTable ++ [deny (8,9)]) stagedJobs (optionJob 6 2 3) (optionJob 9 4 4)) = false :=
    by decide +kernel
  have no : refutes waveTable 5 stagedJobs (optionJob 6 2 3) (optionJob 9 4 4) = true :=
    refutes_of_smaller_matching_failure contained staged_scope failed
  have next : learnable ((waveTable,5),stagedJobs) (6,9) = true := by
    have oneA : (byName stagedJobs 6 == [optionJob 6 2 3]) = true := by decide +kernel
    have oneB : (byName stagedJobs 9 == [optionJob 9 4 4]) = true := by decide +kernel
    unfold learnable
    rw [beq_iff_eq.mp oneA,beq_iff_eq.mp oneB]
    simp [refutesRealization,no]
  refine ⟨firstGone,firstKept,?_⟩
  intro still
  have gate := (List.mem_filter.mp still).2
  simp [next] at gate

def solvedAfterLearning : Rows :=
  [[(1,true),(2,true)],[(3,true),(4,true)],[(5,true),(6,true)],
   [(2,false),(3,false)],[(2,false),(4,false)],[(2,false),(5,false)],[(3,false),(6,false)]]

private theorem sample_cut_fixed :
    cut (collisions solvedAfterLearning) (domains solvedAfterLearning).length (catalogue solvedAfterLearning) =
      catalogue solvedAfterLearning :=
  beq_iff_eq.mp (by decide +kernel)

private theorem sample_normalized :
    NeighborhoodCut.normalized solvedAfterLearning = catalogue solvedAfterLearning := by
  unfold NeighborhoodCut.normalized close
  rw [Function.iterate_fixed sample_cut_fixed]

private abbrev sample : Request :=
  ((collisions solvedAfterLearning,(domains solvedAfterLearning).length),catalogue solvedAfterLearning)
private abbrev sampleNames := seed sample
private abbrev sampleFirst := advance sample sampleNames sampleNames

private theorem sample_first_fixed :
    advance sample sampleNames sampleFirst = sampleFirst :=
  beq_iff_eq.mp (by decide +kernel)

private theorem sample_table_one_pass :
    strengthened sample = working sample.1.1 sampleNames sampleFirst := by
  have count : sampleNames.length = 10 + 1 := by decide +kernel
  have sampleStable : settle sample sampleNames = sampleFirst := by
    unfold settle
    rw [count,Function.iterate_succ_apply]
    change (advance sample sampleNames)^[10] sampleFirst = sampleFirst
    exact Function.iterate_fixed sample_first_fixed 10
  exact congrArg (working sample.1.1 sampleNames) sampleStable

theorem learning_extends_formula_entry :
    solveConditional solvedAfterLearning = none ∧
      ((solveLearned solvedAfterLearning).getD none).isSome = true := by
  have old : runConditional sample = none := by decide +kernel
  have legal : solvedAfterLearning.all legalRow = true := by decide +kernel
  constructor
  · unfold solveConditional
    rw [sample_normalized]
    exact by simpa only [legal,ite_true] using old
  · unfold solveLearned
    rw [sample_normalized]
    simp only [legal,ite_true,runLearned,old,finish,sample_table_one_pass]
    decide +kernel

private def sharedNames : List Job :=
  [optionJob 1 0 0,optionJob 2 0 1,optionJob 1 1 2,optionJob 3 2 0]

theorem repeated_name_cannot_be_learned_from_one_pair :
    refutes [] 3 sharedNames (optionJob 1 0 0) (optionJob 3 2 0) = true ∧
      learnable (([],3),sharedNames) (1,3) = false := by decide +kernel

#print axioms second_wave_changes_a_pair
#print axioms learning_extends_formula_entry
#print axioms repeated_name_cannot_be_learned_from_one_pair

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs
