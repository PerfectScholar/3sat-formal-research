import ResidualProbeSharedSeedPairCoverRookDemandQuotient

/-! Independent leaf omissions can force every subset of one live star. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookDemandQuotient.Lower

def arms (k : Nat) : Edges :=
  (List.range k).flatMap fun x => [(x,k+x),(k+x,2*k)]

theorem arm_mem {k : Nat} {e : Nat × Nat} : e ∈ arms k ↔
    ∃ x < k, e = (x,k+x) ∨ e = (k+x,2*k) := by
  simp [arms,List.mem_flatMap]

theorem leaves_independent {k x y : Nat} (hx : x < k) (hy : y < k) : (x,y) ∉ arms k := by
  intro h
  obtain ⟨i,hi,part | tip⟩ := arm_mem.mp h
  · simp only [Prod.mk.injEq] at part
    omega
  · simp only [Prod.mk.injEq] at tip
    omega

theorem leaf_has_one_neighbor {k x y : Nat} (hx : x < k) :
    y ∈ Pivot.neighbors (arms k) x ↔ y = k+x := by
  rw [Pivot.neighbors_iff]
  constructor
  · rintro (forward | backward)
    · obtain ⟨i,hi,near | far⟩ := arm_mem.mp forward
      · simp only [Prod.mk.injEq] at near
        omega
      · simp only [Prod.mk.injEq] at far
        omega
    · obtain ⟨i,hi,near | far⟩ := arm_mem.mp backward
      · simp only [Prod.mk.injEq] at near
        omega
      · simp only [Prod.mk.injEq] at far
        omega
  · rintro rfl
    exact .inl (arm_mem.mpr ⟨x,hx,.inl rfl⟩)

theorem residual_star (k : Nat) : Pivot.drop (arms k) (List.range k) =
    (List.range k).map (fun i => (k+i,2*k)) := by
  unfold Pivot.drop arms
  rw [List.filter_flatMap,List.map_eq_flatMap]
  apply List.flatMap_congr
  intro i hi
  simp [List.mem_range.mp hi,show ¬ k+i < k by omega,show ¬ 2*k < k by omega]

def signature (k : Nat) (omitted : List Nat) : List Nat :=
  key (vertices (Pivot.drop (arms k) (List.range k))) (omitted.flatMap (Pivot.neighbors (arms k)))

theorem signature_mem {k x : Nat} {omitted : List Nat} (hx : x < k) (within : omitted ⊆ List.range k) :
    k+x ∈ signature k omitted ↔ x ∈ omitted := by
  have live : k+x ∈ vertices (Pivot.drop (arms k) (List.range k)) := by
    rw [residual_star]
    exact vertices_iff.mpr ⟨(k+x,2*k),List.mem_map.mpr ⟨x,List.mem_range.mpr hx,rfl⟩,.inl rfl⟩
  simp only [signature,key_mem,live,true_and,List.mem_flatMap]
  constructor
  · rintro ⟨y,hy,neighbor⟩
    have eq := (leaf_has_one_neighbor (List.mem_range.mp (within hy))).mp neighbor
    have same : x = y := by omega
    exact same.symm ▸ hy
  · intro hx'
    exact ⟨x,hx',(leaf_has_one_neighbor hx).mpr rfl⟩

theorem signature_injective {k : Nat} {a b : List Nat}
    (aSub : a.Sublist (List.range k)) (bSub : b.Sublist (List.range k))
    (equal : signature k a = signature k b) : a = b := by
  have same (x : Nat) : x ∈ a ↔ x ∈ b := by
    constructor
    · intro hx
      have inside := List.mem_range.mp (aSub.subset hx)
      have member := (signature_mem inside aSub.subset).mpr hx
      rw [equal] at member
      exact (signature_mem inside bSub.subset).mp member
    · intro hx
      have inside := List.mem_range.mp (bSub.subset hx)
      have member := (signature_mem inside bSub.subset).mpr hx
      rw [← equal] at member
      exact (signature_mem inside aSub.subset).mp member
  have nodup := List.nodup_range (n := k)
  have perm := (List.perm_ext_iff_of_nodup (aSub.nodup nodup) (bSub.nodup nodup)).mpr same
  have ordered : (List.range k).Pairwise (· ≤ ·) := List.pairwise_le_range
  exact (List.sublist_of_subperm_of_pairwise perm.subperm (ordered.sublist aSub)
    (ordered.sublist bSub)).eq_of_length perm.length_eq

theorem exposed_keys (k : Nat) :
    (((List.range k).sublists').map (signature k)).Nodup ∧
      ((((List.range k).sublists').map (signature k)).dedup).length = 2^k := by
  have unique : (((List.range k).sublists').map (signature k)).Nodup :=
    (List.nodup_sublists'.mpr List.nodup_range).map_on fun _ ha _ hb same =>
      signature_injective (List.mem_sublists'.mp ha) (List.mem_sublists'.mp hb) same
  exact ⟨unique,by simp [List.dedup_eq_self.mpr unique,List.length_sublists']⟩

open CoverPlateau (score)
open TwinQuotient (weightedWithin readWeight)

private theorem weighted_star (tips : List Nat) (hub : Nat) (weights : Edges) (budget : Nat) :
    weightedWithin ((tips.map (fun x => (x,hub)),weights),budget) ↔
      min (readWeight weights hub) (score weights tips.toFinset) ≤ budget := by
  constructor
  · rintro ⟨s,hit,total⟩
    by_cases chosen : hub ∈ s
    · have sub : ({hub} : Finset Nat) ⊆ s := Finset.singleton_subset_iff.mpr chosen
      have bound : readWeight weights hub ≤ score weights s := by
        simpa [score] using (Finset.sum_le_sum_of_subset (f := readWeight weights) sub)
      exact (Nat.min_le_left ..).trans (bound.trans total)
    · have sub : tips.toFinset ⊆ s := fun x hx =>
        (hit (x,hub) (List.mem_map_of_mem (List.mem_toFinset.mp hx))).resolve_right chosen
      have bound : score weights tips.toFinset ≤ score weights s := Finset.sum_le_sum_of_subset sub
      exact (Nat.min_le_right ..).trans (bound.trans total)
  · intro enough
    rcases Nat.le_total (readWeight weights hub) (score weights tips.toFinset) with side | side
    · have fits : readWeight weights hub ≤ budget := by simpa [Nat.min_eq_left side] using enough
      refine ⟨{hub},?_,?_⟩
      · intro e he
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
        exact .inr (Finset.mem_singleton_self hub)
      · simpa using fits
    · have fits : score weights tips.toFinset ≤ budget := by simpa [Nat.min_eq_right side] using enough
      refine ⟨tips.toFinset,?_,fits⟩
      intro e he
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
      exact .inl (List.mem_toFinset.mpr hx)

private theorem signature_avoids_hub {k : Nat} {omitted : List Nat} (only : omitted ⊆ List.range k) :
    2*k ∉ signature k omitted := by
  intro seen
  obtain ⟨x,hx,near⟩ := List.mem_flatMap.mp (key_mem.mp seen).2
  have small := List.mem_range.mp (only hx)
  have eq := (leaf_has_one_neighbor small).mp near
  omega

def survivingTips (k : Nat) (required : List Nat) : List Nat :=
  ((List.range k).filter fun i => !required.contains (k+i)).map (k+·)

theorem symbolic_residual_price {k : Nat} {omitted : List Nat} (only : omitted ⊆ List.range k)
    (weights : Edges) (budget : Nat) :
    weightedWithin ((Pivot.drop (Pivot.drop (arms k) (List.range k)) (signature k omitted),weights),budget) ↔
      min (readWeight weights (2*k)) (score weights (survivingTips k (signature k omitted)).toFinset) ≤ budget := by
  let required := signature k omitted
  have noHub : 2*k ∉ required := signature_avoids_hub only
  have remaining : Pivot.drop (Pivot.drop (arms k) (List.range k)) required =
      (survivingTips k required).map (fun tip => (tip,2*k)) := by
    rw [residual_star]
    simp [Pivot.drop,survivingTips,List.filter_map,List.map_map,Function.comp_def,noHub]
  change weightedWithin ((Pivot.drop (Pivot.drop (arms k) (List.range k)) required,weights),budget) ↔ _
  rw [remaining]
  exact weighted_star _ _ _ _

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookDemandQuotient.Lower
