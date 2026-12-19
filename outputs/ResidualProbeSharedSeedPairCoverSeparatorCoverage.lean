import ResidualProbeSharedSeedPairCoverSeparatorNative

/-! Replay the coupled control and treat an arbitrarily large connected fan. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverSeparator

open Cslib.Logic.PL Cslib.Complexity
open CoverPlateau (score)
open TwinQuotient (WeightedQuery readWeight weightedWithin)

theorem compile_available {width cap : Nat} {q : WeightedQuery} {region cut : List Nat}
    (legal : cut ⊆ region) (size : cut.length ≤ width) (works : screen cap q.1.1 region cut = true) :
    (compile width cap q region).isSome = true := by
  cases h : compile width cap q region with
  | none =>
    have no := (compile_none.mp h) cut legal size
    simp [works] at no
  | some p => rfl

theorem solve_supported {width cap : Nat} {q : WeightedQuery}
    (ready : (compile width cap q (vertices q.1.1)).isSome = true) :
    (solve width cap q).isSome = true := by
  cases h : compile width cap q (vertices q.1.1) with
  | none => simp [h] at ready
  | some p => simp [solve,minimumAt,h]

def fanEdges (n : Nat) : Edges := (List.range n).map fun i => (0,i+1)

def fanWeights (n rootWeight : Nat) : Edges := (0,rootWeight) :: (List.range n).map fun i => (i+1,1)

def fanQuery (n rootWeight budget : Nat) : WeightedQuery := ((fanEdges n,fanWeights n rootWeight),budget)

private def leafNames (n : Nat) : Finset Nat := (Finset.range n).image (·+1)

private theorem fan_edge {n : Nat} {e : Nat × Nat} :
    e ∈ fanEdges n ↔ ∃ i < n, (0,i+1) = e := by simp [fanEdges]

private theorem fan_leaf_weight {n w i : Nat} (hi : i < n) : readWeight (fanWeights n w) (i+1) = 1 := by
  let table : Edges := (List.range n).map fun j => (j+1,1)
  have enter : (i+1,1) ∈ table := List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  have weight : readWeight table (i+1) = 1 := by
    unfold readWeight
    cases found : table.find? (fun p => p.1 == i+1) with
    | none => exact (List.find?_eq_none.mp found _ enter (by simp)).elim
    | some row =>
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
      rfl
  simpa [fanWeights,readWeight,table] using weight

private theorem fan_leaf_score (n w : Nat) : score (fanWeights n w) (leafNames n) = n := by
  have size : (leafNames n).card = n := by
    unfold leafNames
    rw [Finset.card_image_of_injective _
      (show Function.Injective (fun x : Nat => x+1) by intro a b h; exact Nat.add_right_cancel h),
      Finset.card_range]
  calc
    score (fanWeights n w) (leafNames n) = ∑ _ ∈ leafNames n, (1 : Nat) := by
      apply Finset.sum_congr rfl
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact fan_leaf_weight (Finset.mem_range.mp hi)
    _ = n := by simp [size]

theorem fan_cost (n w budget : Nat) :
    weightedWithin (fanQuery n w budget) ↔ min w n ≤ budget := by
  constructor
  · rintro ⟨s,cover,limit⟩
    change score (fanWeights n w) s ≤ budget at limit
    by_cases center : 0 ∈ s
    · have one := Finset.single_le_sum (f := readWeight (fanWeights n w)) (fun _ _ => Nat.zero_le _) center
      change readWeight (fanWeights n w) 0 ≤ score (fanWeights n w) s at one
      have price : readWeight (fanWeights n w) 0 = w := rfl
      rw [price] at one
      exact (Nat.min_le_left ..).trans (one.trans limit)
    · have all : leafNames n ⊆ s := by
        intro x hx
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
        exact (cover (0,i+1) (fan_edge.mpr ⟨i,Finset.mem_range.mp hi,rfl⟩)).resolve_left center
      have cost : score (fanWeights n w) (leafNames n) ≤ score (fanWeights n w) s :=
        Finset.sum_le_sum_of_subset all
      rw [fan_leaf_score] at cost
      exact (Nat.min_le_right ..).trans (cost.trans limit)
  · intro fits
    rcases Nat.le_total w n with rootCheap | leavesCheap
    · refine ⟨{0},?_,?_⟩
      · intro e he
        obtain ⟨_,_,rfl⟩ := fan_edge.mp he
        exact .inl (Finset.mem_singleton_self _)
      · change score (fanWeights n w) {0} ≤ budget
        unfold score
        simpa only [Finset.sum_singleton,Nat.min_eq_left rootCheap] using
          (show readWeight (fanWeights n w) 0 ≤ budget from (Nat.min_eq_left rootCheap ▸ fits))
    · refine ⟨leafNames n,?_,?_⟩
      · intro e he
        obtain ⟨i,hi,rfl⟩ := fan_edge.mp he
        exact .inr (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩)
      · change score (fanWeights n w) (leafNames n) ≤ budget
        rwa [fan_leaf_score,← Nat.min_eq_right leavesCheap]

theorem fan_screen (n : Nat) :
    screen 1 (fanEdges n) (vertices (fanEdges n)) [0] = true := by
  let rest := (remaining (vertices (fanEdges n)) ([0] : List Nat).dedup).dedup
  have out : (0 : Nat) ∉ rest := by simp [rest,remaining]
  have edges : CoverPlateau.inner (fanEdges n) rest = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro e he
    obtain ⟨base,first,_⟩ := CoverPlateau.mem_inner.mp he
    obtain ⟨_,_,rfl⟩ := fan_edge.mp base
    exact out first
  have none : Components.split [] = [] := rfl
  have noNames : vertices ([] : Edges) = [] := rfl
  change (CoverAdditive.parts (fanEdges n) rest).all _ = true
  rw [CoverAdditive.parts,edges,CoverAdditive.partition,none]
  simp [CoverAdditive.isolated,noNames]

theorem fan_solve {n w budget : Nat} (positive : 0 < n) :
    solve 1 1 (fanQuery n w budget) = some (decide (min w n ≤ budget)) := by
  have present : 0 ∈ vertices (fanEdges n) :=
    vertices_iff.mpr ⟨(0,1),fan_edge.mpr ⟨0,positive,rfl⟩,.inl rfl⟩
  have legal : [0] ⊆ vertices (fanEdges n) :=
    fun x hx => (List.mem_singleton.mp hx).symm ▸ present
  have compiled := compile_available (q := fanQuery n w budget) (width := 1)
    legal (show ([0] : List Nat).length ≤ 1 from le_rfl) (fan_screen n)
  have ready := solve_supported compiled
  cases h : solve 1 1 (fanQuery n w budget) with
  | none => simp [h] at ready
  | some answer =>
    have eq : answer = decide (min w n ≤ budget) := by
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq] using ((solve_exact h).trans (fan_cost n w budget))
    exact congrArg some eq

namespace Coverage

def triangle (budget : Nat) : WeightedQuery :=
  (([(0,1),(1,2),(2,0)],[(0,1),(1,1),(2,1)]),budget)

theorem triangle_guard :
    ((cacheAt 1 (triangle 2) [0,1,2] [0,1]).map fun p => (admitted p [] [],stateCost (triangle 2) p [] [])) =
      some (false,1) ∧
    solve 1 1 (triangle 2) = none ∧ solve 2 1 (triangle 2) = some true ∧
    solve 2 1 (triangle 1) = some false := by
  decide +kernel

theorem coupled_boundary_control :
    let q := CoverAdditive.Coverage.connected
    let region := CoverAdditive.Coverage.fourNames
    minimumAt 0 2 q region [4] = none ∧ minimumAt 1 2 q region [4] = some 7 ∧
      minimumAt 1 2 q region [] = some 12 := by
  decide +kernel

theorem fan_control :
    CoverAdditive.whole 1 (fanQuery 4 3 3) = none ∧
      solve 1 1 (fanQuery 4 3 3) = some true ∧ solve 1 1 (fanQuery 4 3 2) = some false := by
  decide +kernel

end Coverage

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverSeparator
