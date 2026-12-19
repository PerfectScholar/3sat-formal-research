import ResidualProbeSharedSeedPairDoubleCoverComponentNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch

private def triangleA : Edges := [(0,1),(1,2),(2,0)]
private def triangleB : Edges := [(3,4),(4,5),(5,3)]
private def twoTriangles : Edges := triangleA++triangleB

private theorem triangle_a_fixed : Tie.pick triangleA = none :=
  (checked_one_iff_fixed triangleA).mp (by decide +kernel)

private theorem triangle_b_fixed : Tie.pick triangleB = none :=
  (checked_one_iff_fixed triangleB).mp (by decide +kernel)

private theorem triangle_a_lower : relaxation triangleA = 3 :=
  (relaxation_at_fixed triangle_a_fixed).trans (by decide +kernel)

private theorem triangle_b_lower : relaxation triangleB = 3 :=
  (relaxation_at_fixed triangle_b_fixed).trans (by decide +kernel)

private theorem triangle_a_exact : Pivot.Exact triangleA 2 := by
  refine ⟨⟨{0,1},by decide +kernel,?_,by decide +kernel⟩,?_⟩
  · unfold edgeCover triangleA
    decide +kernel
  intro t covers
  have bound := Tie.stalled_strict_bound triangle_a_fixed (by decide +kernel) covers
  have active : (vertices triangleA).toFinset.card = 3 := by decide +kernel
  omega

private theorem triangle_b_exact : Pivot.Exact triangleB 2 := by
  refine ⟨⟨{3,4},by decide +kernel,?_,by decide +kernel⟩,?_⟩
  · unfold edgeCover triangleB
    decide +kernel
  intro t covers
  have bound := Tie.stalled_strict_bound triangle_b_fixed (by decide +kernel) covers
  have active : (vertices triangleB).toFinset.card = 3 := by decide +kernel
  omega

private theorem triangle_a_gap : gap triangleA = 1 := by
  have cost := capped_price_value triangle_a_exact (vertices triangleA).length
  have enough : 2 ≤ (vertices triangleA).length := by decide +kernel
  rw [ite_eq_left enough] at cost
  simp [gap,minimumCost,cost,triangle_a_lower]

private theorem triangle_b_gap : gap triangleB = 1 := by
  have cost := capped_price_value triangle_b_exact (vertices triangleB).length
  have enough : 2 ≤ (vertices triangleB).length := by decide +kernel
  rw [ite_eq_left enough] at cost
  simp [gap,minimumCost,cost,triangle_b_lower]

private theorem triangle_parts :
    Components.split twoTriangles = [triangleA,triangleB] ∨
      Components.split twoTriangles = [triangleB,triangleA] := by decide +kernel

theorem triangle_root_lower : relaxation twoTriangles = 6 := by
  rw [split_relaxation_eq]
  rcases triangle_parts with h | h <;> simp [h,totalRelaxation,triangle_a_lower,triangle_b_lower]

theorem triangles_zero_probes : solveFactoredMeasured (twoTriangles,3) = (false,0) := by
  have firstA : firstBudget triangleA = 2 := by simp [firstBudget,triangle_a_lower]
  have firstB : firstBudget triangleB = 2 := by simp [firstBudget,triangle_b_lower]
  have capA : componentLimit triangleA 0 = 1 := by
    simp [componentLimit,triangle_a_lower,show (vertices triangleA).length = 3 by decide +kernel]
  have capB : componentLimit triangleB 0 = 1 := by
    simp [componentLimit,triangle_b_lower,show (vertices triangleB).length = 3 by decide +kernel]
  have priceA : cappedPrice triangleA (componentLimit triangleA 0) = (none,0) := by
    simp [cappedPrice,capA,firstA]
  have priceB : cappedPrice triangleB (componentLimit triangleB 0) = (none,0) := by
    simp [cappedPrice,capB,firstB]
  have room : totalRelaxation (Components.split twoTriangles) = 6 :=
    (split_relaxation_eq twoTriangles).symm.trans triangle_root_lower
  have packet : initialForest (twoTriangles,3) = some (Components.split twoTriangles,0) := by
    unfold initialForest
    simp only [room,show 2*3 = 6 by decide,le_refl,ite_true,Nat.sub_self]
  rw [solve_factored_uses_initial,packet]
  rcases triangle_parts with h | h <;> simp [h,spend,priceA,priceB]

private theorem previous_search_visits_root (q : SearchQuery) : 0 < (solveMeasured q).2 := by
  unfold solveMeasured
  split
  · decide
  · cases h : (advance q).1 <;> simp only [runSearch,h] <;> omega

theorem triangles_previous_search_visits_root : 0 < (solveMeasured (twoTriangles,3)).2 :=
  previous_search_visits_root _

theorem triangles_four_budget : solveFactored (twoTriangles,4) = true := by
  apply (solve_factored_exact _).mpr
  refine ⟨{0,1,3,4},?_,by decide +kernel⟩
  unfold edgeCover twoTriangles triangleA triangleB
  decide +kernel

theorem triangles_factored_bound :
    componentTreeBound (Components.split twoTriangles) = 10 := by
  rcases triangle_parts with h | h <;>
    simp [h,componentTreeBound,triangle_a_gap,triangle_b_gap,Nat.fib]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch
