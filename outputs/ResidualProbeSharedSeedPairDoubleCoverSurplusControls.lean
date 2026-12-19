import ResidualProbeSharedSeedPairDoubleCoverSurplusClosure

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold

open Pivot (neighbors)

private def triangle : Edges := [(0,1),(0,2),(1,2)]

theorem adjacent_head_retains_loop :
    Good triangle (0,[0],[1,2]) ∧ fold triangle (0,[0],[1,2]) = [(0,0)] ∧
      ∀ k, Tie.FixedPoint.within (triangle,k) ↔ 1 ≤ k ∧ Tie.FixedPoint.within ([(0,0)],k-1) := by
  have region : Good triangle (0,[0],[1,2]) := by
    constructor <;> decide +kernel
  have transformed : fold triangle (0,[0],[1,2]) = [(0,0)] := by decide +kernel
  have strict : SurplusAtLeast triangle 1 := (margin_check_exact triangle 1).mp (by decide +kernel)
  refine ⟨region,transformed,fun k => ?_⟩
  simpa only [transformed,List.length_cons,List.length_nil] using fold_budget_exact region strict k

private def wide : Edges :=
  [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),
    (2,5),(2,6),(3,5),(3,6),(4,5),(4,6),(5,6)]

private def wideFolded : Edges := [(0,5),(0,6),(0,5),(0,6),(0,5),(0,6),(5,6)]

theorem independent_head_folds_two_vertices :
    Good wide (0,[0,1],[2,3,4]) ∧ fold wide (0,[0,1],[2,3,4]) = wideFolded ∧
      ∀ k, Tie.FixedPoint.within (wide,k) ↔ 2 ≤ k ∧ Tie.FixedPoint.within (wideFolded,k-2) := by
  have region : Good wide (0,[0,1],[2,3,4]) := by
    constructor <;> decide +kernel
  have transformed : fold wide (0,[0,1],[2,3,4]) = wideFolded := by decide +kernel
  have strict : SurplusAtLeast wide 1 := (margin_check_exact wide 1).mp (by decide +kernel)
  refine ⟨region,transformed,fun k => ?_⟩
  simpa only [transformed,List.length_cons,List.length_nil] using fold_budget_exact region strict k

theorem beyond_single_vertex_fold :
    Leaves.Closure.Folding.choose wide = none ∧
      ∃ b, discover wide = some b ∧ 2 ≤ b.2.1.length ∧
        (vertices (fold wide b)).length+4 ≤ (vertices wide).length := by
  have degree : ∀ v ∈ vertices wide, 3 ≤ (neighbors wide v).length := by decide +kernel
  have fixed := (checked_one_iff_fixed wide).mp (by decide +kernel)
  have active : (discover wide).isSome := by
    cases result : discover wide with
    | none =>
      have margin := (stops_at_margin_two fixed).mp result
      have bad := (margin_check_exact wide 2).mpr margin
      have control : marginCheck wide 2 = false := by decide +kernel
      simp [control] at bad
    | some b => rfl
  obtain ⟨b,found⟩ := Option.isSome_iff_exists.mp active
  have ok := (discovered_good found).1
  have head : neighbors wide b.1 ⊆ b.2.2 := by
    intro x near
    exact (Pivot.neighbors_iff.mp near).elim (fun he => (ok.links _ he).1 ok.anchor)
      (fun he => (ok.links _ he).2 ok.anchor)
  have size := (Pivot.neighbors_nodup wide b.1).length_le_of_subset head
  have degreeHere := degree b.1 (ok.sideLive ok.anchor)
  have balance := ok.oneExtra
  have shrunk := fold_shrinks_by_twice_side ok
  exact ⟨by decide +kernel,⟨b,found,by omega,by omega⟩⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold
