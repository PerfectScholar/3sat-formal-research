import ResidualPhaseRelativeBorderMinimum
import ResidualPhaseRelativeBorderExamples

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.Minimum

open Cslib.Logic.PL

private theorem summary_width : WidthTwo exampleRegion.1 exampleSummary := by
  simp [WidthTwo,exampleRegion,names,exampleSummary]

private theorem summary_rep : Represents exampleRegion.1 (phaseAnswers exampleFormula exampleRegion) exampleSummary := by
  rw [example_phaseAnswers_exact]
  rintro ⟨x,y,z⟩ b hs
  cases x <;> cases y <;> cases z <;> cases b <;>
    first | rfl | exact (by revert hs; decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem example_hull_cost : ∃ raw, summarize exampleFormula exampleRegion = some raw ∧ bits raw = 370 := by
  refine ⟨hull exampleRegion.1 (yesPhases (phaseAnswers exampleFormula exampleRegion)),
    read_complete example_ready summary_width summary_rep,?_⟩
  rw [example_phaseAnswers_exact]
  decide

theorem example_removed_cost : bits (TwoTerminal.localRows exampleFormula exampleRegion.2) = 108 := by decide

theorem example_hull_over_budget : ∃ raw, summarize exampleFormula exampleRegion = some raw ∧
    bits (TwoTerminal.localRows exampleFormula exampleRegion.2) < bits raw := by
  obtain ⟨raw,hit,cost⟩ := example_hull_cost
  exact ⟨raw,hit,by rw [example_removed_cost,cost]; decide⟩

theorem example_minimum_cost : ∃ g, minimum exampleFormula exampleRegion = some g ∧ bits g ≤ 45 := by
  obtain ⟨g,hit,bounded⟩ := minimum_optimal example_ready summary_width summary_rep
  have witness : bits exampleSummary = 45 := by decide
  exact ⟨g,hit,witness ▸ bounded⟩

theorem example_minimum_under_budget : ∃ g, minimum exampleFormula exampleRegion = some g ∧
    bits g < bits (TwoTerminal.localRows exampleFormula exampleRegion.2) := by
  obtain ⟨g,hit,bounded⟩ := example_minimum_cost
  rw [example_removed_cost]
  exact ⟨g,hit,bounded.trans_lt (by decide)⟩

theorem example_reduce_fits : (reduce exampleFormula exampleRegion).isSome = true := by
  obtain ⟨g,hit,small⟩ := example_minimum_under_budget
  simp [reduce,hit,cap,small.le]

end CanonicalResidual.ProjectionWidth.RelativeBorder.Minimum
