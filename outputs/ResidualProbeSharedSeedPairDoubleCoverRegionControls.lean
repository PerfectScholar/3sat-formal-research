import ResidualProbeSharedSeedPairDoubleCoverRegionNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold

open Pivot (drop)

private def graph : Edges :=
  [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),
    (2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

private def block : Block := (0,[0,1],[2,3,4,5])

private theorem region : Region graph block 2 := by
  constructor <;> decide +kernel

private theorem fixed : Tie.pick graph = none := (checked_one_iff_fixed graph).mp (by decide +kernel)

private theorem marginTwo : SurplusAtLeast graph 2 := (margin_check_exact graph 2).mp (by decide +kernel)

private theorem sideCost : relaxation (drop graph [0,1]) = 4 := by
  have localFixed := (checked_one_iff_fixed (drop graph [0,1])).mp (by decide +kernel)
  rw [relaxation_at_fixed localFixed]
  decide +kernel

private theorem oneCost : relaxation (drop graph [0]) = 5 := by
  have localFixed := (checked_one_iff_fixed (drop graph [0])).mp (by decide +kernel)
  rw [relaxation_at_fixed localFixed]
  decide +kernel

theorem joint_sides_outpace_single_pin :
    paidRelaxation graph [0] = relaxation graph+1 ∧
    paidRelaxation graph [0,1] = relaxation graph+2 ∧
    paidRelaxation graph [2,3,4,5] = relaxation graph+2 := by
  rw [relaxation_at_fixed fixed]
  have verticesCount : (vertices graph).length = 6 := by decide +kernel
  rw [verticesCount]
  refine ⟨?_,?_,?_⟩
  · unfold paidRelaxation
    rw [oneCost]
    rfl
  · unfold paidRelaxation
    rw [sideCost]
    rfl
  · have cost := head_branch_exact_relaxation region marginTwo
    simpa only [block,verticesCount] using cost

theorem joint_answers_at_budget_four :
    ¬Tie.FixedPoint.within (drop graph [0,1],2) ∧
    Tie.FixedPoint.within (drop graph [2,3,4,5],0) ∧ Tie.FixedPoint.within (graph,4) := by
  have no : ¬Tie.FixedPoint.within (drop graph [0,1],2) := by
    rintro ⟨t,cover,cap⟩
    have localFixed := (checked_one_iff_fixed (drop graph [0,1])).mp (by decide +kernel)
    have active : drop graph [0,1] ≠ [] := by decide +kernel
    have lower := Tie.stalled_strict_bound localFixed active cover
    have count : (vertices (drop graph [0,1])).toFinset.card = 4 := by decide +kernel
    omega
  have empty : drop graph [2,3,4,5] = [] := by decide +kernel
  have yes : Tie.FixedPoint.within (drop graph [2,3,4,5],0) :=
    ⟨∅,by simp [empty,edgeCover],by simp⟩
  exact ⟨no,yes,(split_region_exact (k := 4) region marginTwo).mpr (.inr ⟨by decide +kernel,yes⟩)⟩

theorem automatic_minimum_is_two : ∃ p, plan graph = some p ∧ p.1 = 2 := by
  have active : (0 : Nat) ∈ vertices graph := by decide +kernel
  have noLoop : (0,0) ∉ graph := by decide +kernel
  obtain ⟨p,found⟩ := Option.isSome_iff_exists.mp (plan_exists fixed active noLoop)
  have lower := (planned_margin_iff found 2).mp marginTwo
  have noThree : ¬SurplusAtLeast graph 3 := by
    intro h
    have check := (margin_check_exact graph 3).mpr h
    have bad : marginCheck graph 3 = false := by decide +kernel
    simp [bad] at check
  have upper : ¬3 ≤ p.1 := fun h => noThree ((planned_margin_iff found 3).mpr h)
  exact ⟨p,found,by omega⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold
