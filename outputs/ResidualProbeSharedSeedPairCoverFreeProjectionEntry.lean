import ResidualProbeSharedSeedPairCoverFreeProjection

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FreeProjection

open TwinQuotient (WeightedQuery weightedWithin readWeight)
open ConstantProfile (freeNames mem_free)
open DemandUnions (Names)

private theorem vertex_count (g : Edges) : (vertices g).toFinset.card = (vertices g).length :=
  List.toFinset_card_of_nodup (List.nodup_dedup _)

theorem strip_vertex_bound (q : WeightedQuery) (xs : Names) :
    (vertices (strip q xs).1.1).toFinset.card ≤ (vertices q.1.1).toFinset.card :=
  Finset.card_le_card (fun _ h => List.mem_toFinset.mpr (strip_vertices (List.mem_toFinset.mp h)).1)

theorem strip_removes_active {q : WeightedQuery} {xs : Names} {x : Nat}
    (active : x ∈ vertices q.1.1) (free : x ∈ freeNames q.1.2 xs) :
    (vertices (strip q xs).1.1).length < (vertices q.1.1).length := by
  have sub : (vertices (strip q xs).1.1).toFinset ⊆ (vertices q.1.1).toFinset := fun _ h =>
    List.mem_toFinset.mpr (strip_vertices (List.mem_toFinset.mp h)).1
  have missing : x ∉ (vertices (strip q xs).1.1).toFinset := fun h =>
    (strip_vertices (List.mem_toFinset.mp h)).2 free
  have strict := Finset.card_lt_card (ssubset_of_subset_of_ne sub
    (fun eq => missing (eq.symm ▸ List.mem_toFinset.mpr active)))
  simpa only [vertex_count] using strict

def normalize (q : WeightedQuery) : WeightedQuery := strip q (vertices q.1.1)

theorem normalize_exact (q : WeightedQuery) : weightedWithin (normalize q) ↔ weightedWithin q := strip_exact ..

theorem normalize_positive {q : WeightedQuery} {x : Nat} (active : x ∈ vertices (normalize q).1.1) :
    0 < readWeight (normalize q).1.2 x := by
  obtain ⟨old,nonfree⟩ := strip_vertices active
  exact Nat.pos_of_ne_zero (fun h => nonfree (mem_free.mpr ⟨old,h⟩))

theorem normalize_idempotent (q : WeightedQuery) : normalize (normalize q) = normalize q := by
  let rest := normalize q
  have empty : freeNames rest.1.2 (vertices rest.1.1) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x h
    obtain ⟨active,weight⟩ := mem_free.mp h
    exact (Nat.ne_of_gt (normalize_positive active)) weight
  change ((Pivot.drop rest.1.1 (freeNames rest.1.2 (vertices rest.1.1)),rest.1.2),rest.2) = rest
  rw [empty]
  simp [Pivot.drop]

def offer (q : WeightedQuery) (xs : Names) : Option WeightedQuery :=
  let next := project q xs
  (ConstantProfile.offer next.1 next.2).orElse fun _ =>
    if (vertices next.1.1.1).length < (vertices q.1.1).length then some next.1 else none

theorem offer_refines {q result : WeightedQuery} {xs : Names} (h : offer q xs = some result) :
    (weightedWithin q ↔ weightedWithin result) ∧
      (result = WeightedTwins.rejected ∨ (vertices result.1.1).toFinset.card < (vertices q.1.1).toFinset.card) := by
  let next := strip q xs
  let remainder := live next xs
  change (ConstantProfile.offer next remainder).orElse (fun _ =>
    if (vertices next.1.1).length < (vertices q.1.1).length then some next else none) = some result at h
  cases sent : ConstantProfile.offer next remainder with
  | some out =>
    have same : out = result := by simpa [sent] using h
    subst out
    obtain ⟨exactly,strict⟩ := ConstantProfile.offer_refines sent
    exact ⟨(strip_exact q _).symm.trans exactly,strict.imp id (fun s => s.trans_le (strip_vertex_bound q xs))⟩
  | none =>
    by_cases dropped : (vertices next.1.1).length < (vertices q.1.1).length
    · have same : next = result := by simpa [sent,dropped] using h
      rw [← same]
      exact ⟨(strip_exact q xs).symm,.inr (by simpa only [vertex_count] using dropped)⟩
    · simp [sent,dropped] at h

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FreeProjection
