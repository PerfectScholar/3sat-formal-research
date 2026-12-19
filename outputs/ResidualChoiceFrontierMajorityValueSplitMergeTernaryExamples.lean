import ResidualChoiceFrontierMajorityValueSplitMergeTernaryNative
import ResidualChoiceFrontierMajorityValueSplitMergeExamples

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.TernarySharing

theorem parallel_took_exact_branch :
    checkSharing parallelPaths = none ∧ checkTernary parallelPaths = some true := by
  refine ⟨parallel_sharing_declines,?_⟩
  have small : ∀ r ∈ parallelPaths,r.length ≤ 3 := by simp [parallelPaths]
  obtain ⟨b,h⟩ := (checkTernary_total parallelPaths).mpr small
  have yes := (checkTernary_exact h).mpr parallel_faithful
  rwa [yes] at h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
theorem crossed_find_bad : findBad crossed = some (0,4) := by decide +kernel

theorem crossed_ternary_rejected : checkTernary crossed = some false := by
  have fits : (crossed.all fun r => decide (r.length ≤ 3)) = true := by decide
  simp [checkTernary,fits,crossed_find_bad]

def fourChain : Form := [[0,1,2,3]]

theorem four_chain_faithful : Faithful fourChain := by
  intro b
  refine ⟨lifts_source,fun source => ?_⟩
  obtain ⟨a,keep,read⟩ := ladder_lifts (ns := [0,1,2,3]) (by decide) b
    (source [0,1,2,3] List.mem_cons_self)
  exact ⟨a,by simpa [merge,fourChain] using keep,congrFun read⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
theorem four_chain_requires_width_guard :
    findBad fourChain = some (0,3) ∧ checkTernary fourChain = none := by decide +kernel

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.TernarySharing
