import ResidualProbeSharedSeedPairDoubleCoverSurplusDiscover

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold

open Pivot (drop)

theorem pay_head_after_missing_side {g : Edges} {b : Block} {d : Nat} (ok : Region g b d)
    (margin : SurplusAtLeast g d) {t : Finset Nat} (covers : edgeCover g t)
    (missing : (b.2.1.toFinset \ t).Nonempty) :
    ∃ w : Finset Nat, edgeCover g w ∧ b.2.2.toFinset ⊆ w ∧ w.card ≤ t.card := by
  let I := b.2.1.toFinset
  let H := b.2.2.toFinset
  let outside := t \ (I ∪ H)
  let w := outside ∪ H
  have localBound : H.card ≤ (t ∩ (I ∪ H)).card := by
    rw [List.toFinset_card_of_nodup ok.headUnique,ok.headLength]
    exact missing_side_cost ok margin covers missing
  refine ⟨w,?_,Finset.subset_union_right,?_⟩
  · intro e edge
    have links := ok.links e edge
    by_cases left : e.1 ∈ b.2.1
    · exact .inr (Finset.mem_union_right _ (List.mem_toFinset.mpr (links.1 left)))
    by_cases right : e.2 ∈ b.2.1
    · exact .inl (Finset.mem_union_right _ (List.mem_toFinset.mpr (links.2 right)))
    have keep {x : Nat} (selected : x ∈ t) (side : x ∉ b.2.1) : x ∈ w := by
      by_cases head : x ∈ b.2.2
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr head)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨selected,by simp [I,H,side,head]⟩)
    exact (covers e edge).imp (fun h => keep h left) (fun h => keep h right)
  · have partition : outside.card+(t ∩ (I ∪ H)).card = t.card := Finset.card_sdiff_add_card_inter t _
    exact (Finset.card_union_le outside H).trans ((Nat.add_le_add_left localBound _).trans_eq partition)

theorem split_region_exact {g : Edges} {b : Block} {d k : Nat} (ok : Region g b d)
    (margin : SurplusAtLeast g d) : Tie.FixedPoint.within (g,k) ↔
      (b.2.1.length ≤ k ∧ Tie.FixedPoint.within (drop g b.2.1,k-b.2.1.length)) ∨
      (b.2.2.length ≤ k ∧ Tie.FixedPoint.within (drop g b.2.2,k-b.2.2.length)) := by
  have side := force_budget (k := k) ok.sideUnique ok.sideLive
  have head := force_budget (k := k) ok.headUnique ok.headLive
  constructor
  · rintro ⟨t,hit,cost⟩
    by_cases all : b.2.1.toFinset ⊆ t
    · exact .inl (side.mp ⟨t,hit,all,cost⟩)
    · have missing : (b.2.1.toFinset \ t).Nonempty := by
        by_contra empty
        apply all
        intro x hx
        by_contra outside
        exact empty ⟨x,Finset.mem_sdiff.mpr ⟨hx,outside⟩⟩
      obtain ⟨w,whit,wpaid,wsize⟩ := pay_head_after_missing_side ok margin hit missing
      exact .inr (head.mp ⟨w,whit,wpaid,wsize.trans cost⟩)
  · rintro (selected | selected)
    · obtain ⟨t,hit,_,size⟩ := side.mpr selected
      exact ⟨t,hit,size⟩
    · obtain ⟨t,hit,_,size⟩ := head.mpr selected
      exact ⟨t,hit,size⟩

theorem relaxation_le_active (g : Edges) : relaxation g ≤ (vertices g).length := by
  let V := (vertices g).toFinset
  have hit : edgeCover (lifted g) (packed V ∅) := packed_cover.mpr fun e he =>
    ⟨.inl (List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inl rfl⟩)),
      .inl (List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inr rfl⟩))⟩
  have bound := (relaxation_exact g).2 _ hit
  have count : V.card = (vertices g).length := List.toFinset_card_of_nodup (List.nodup_dedup _)
  simpa only [packed_card,count,Finset.card_empty,Nat.add_zero] using bound

theorem side_absent_after_head {g : Edges} {b : Block} {d x : Nat} (ok : Region g b d)
    (side : x ∈ b.2.1) : x ∉ vertices (drop g b.2.2) := by
  intro used
  obtain ⟨e,inside,endpoint⟩ := vertices_iff.mp used
  obtain ⟨edge,fstFree,sndFree⟩ := Pivot.drop_iff.mp inside
  obtain ⟨left,right⟩ := ok.links e edge
  rcases endpoint with rfl | rfl
  · exact sndFree (left side)
  · exact fstFree (right side)

theorem head_branch_exact_relaxation {g : Edges} {b : Block} {d : Nat} (ok : Region g b d)
    (margin : SurplusAtLeast g d) : paidRelaxation g b.2.2 = (vertices g).length+d := by
  let I := b.2.1.toFinset
  let H := b.2.2.toFinset
  let U := (vertices (drop g b.2.2)).toFinset
  let V := (vertices g).toFinset
  have apart : Disjoint U (I ∪ H) := by
    apply Finset.disjoint_left.mpr
    intro x hx taken
    have live := List.mem_toFinset.mp hx
    exact (Finset.mem_union.mp taken).elim
      (fun h => side_absent_after_head ok (List.mem_toFinset.mp h) live)
      (fun h => (drop_vertex_names live).2 (List.mem_toFinset.mp h))
  have within : U ∪ (I ∪ H) ⊆ V := Finset.union_subset
    (fun _ hx => List.mem_toFinset.mpr (drop_vertex_names (List.mem_toFinset.mp hx)).1)
    (Finset.union_subset (fun _ hi => List.mem_toFinset.mpr (ok.sideLive (List.mem_toFinset.mp hi)))
      (fun _ hh => List.mem_toFinset.mpr (ok.headLive (List.mem_toFinset.mp hh))))
  have count := Finset.card_le_card within
  have iCount : I.card = b.2.1.length := List.toFinset_card_of_nodup ok.sideUnique
  have hCount : H.card = b.2.2.length := List.toFinset_card_of_nodup ok.headUnique
  have uCount : U.card = (vertices (drop g b.2.2)).length := List.toFinset_card_of_nodup (List.nodup_dedup _)
  have vCount : V.card = (vertices g).length := List.toFinset_card_of_nodup (List.nodup_dedup _)
  rw [Finset.card_union_of_disjoint apart,Finset.card_union_of_disjoint ok.apart,iCount,hCount,uCount,vCount] at count
  have small := relaxation_le_active (drop g b.2.2)
  have wide := ok.headLength
  obtain ⟨t,inLift,hit,size,_,absent⟩ := extend_relaxation ok.headUnique ok.headLive
  have notHead : b.1 ∉ b.2.2 := fun h => Finset.disjoint_left.mp ok.apart
    (List.mem_toFinset.mpr ok.anchor) (List.mem_toFinset.mpr h)
  have big := surplus_of_omitted_cover margin inLift hit (ok.sideLive ok.anchor)
    (absent b.1 notHead (side_absent_after_head ok ok.anchor))
  rw [size] at big
  unfold paidRelaxation at big ⊢
  omega

theorem side_branch_relaxation_bounds {g : Edges} {b : Block} {d : Nat} (ok : Region g b d)
    (margin : SurplusAtLeast g d) :
    (vertices g).length+min b.2.1.length d ≤ paidRelaxation g b.2.1 ∧
      paidRelaxation g b.2.1 ≤ (vertices g).length+b.2.1.length := by
  obtain ⟨t,legal,hit,cost,force,_⟩ := extend_relaxation ok.sideUnique ok.sideLive
  constructor
  · by_cases h : ∃ x ∈ vertices g, x ∉ either g t
    · obtain ⟨x,live,missing⟩ := h
      rw [← cost]
      exact (Nat.add_le_add_left (min_le_right _ _) _).trans (surplus_of_omitted_cover margin legal hit live missing)
    · let V := (vertices g).toFinset
      have all : either g t = V := by
        apply Finset.Subset.antisymm
        · exact Finset.union_subset (fun _ hx => (Finset.mem_filter.mp hx).1) (fun _ hx => (Finset.mem_filter.mp hx).1)
        · intro x hx
          by_contra missing
          exact h ⟨x,List.mem_toFinset.mp hx,missing⟩
      have value := profile_card legal
      have active : V.card = (vertices g).length := List.toFinset_card_of_nodup (List.nodup_dedup _)
      have selected := Finset.card_le_card force
      rw [List.toFinset_card_of_nodup ok.sideUnique] at selected
      rw [all,active] at value
      rw [← cost,value]
      exact Nat.add_le_add_left ((min_le_left _ _).trans selected) _
  · let I := b.2.1.toFinset
    let U := (vertices (drop g b.2.1)).toFinset
    let V := (vertices g).toFinset
    have apart : Disjoint U I := Finset.disjoint_left.mpr (fun _ hx hi =>
      (drop_vertex_names (List.mem_toFinset.mp hx)).2 (List.mem_toFinset.mp hi))
    have included : U ∪ I ⊆ V := Finset.union_subset
      (fun _ hx => List.mem_toFinset.mpr (drop_vertex_names (List.mem_toFinset.mp hx)).1)
      (fun _ hx => List.mem_toFinset.mpr (ok.sideLive (List.mem_toFinset.mp hx)))
    have count := Finset.card_le_card included
    have iCount : I.card = b.2.1.length := List.toFinset_card_of_nodup ok.sideUnique
    have uCount : U.card = (vertices (drop g b.2.1)).length := List.toFinset_card_of_nodup (List.nodup_dedup _)
    have vCount : V.card = (vertices g).length := List.toFinset_card_of_nodup (List.nodup_dedup _)
    rw [Finset.card_union_of_disjoint apart,iCount,uCount,vCount] at count
    have upper := relaxation_le_active (drop g b.2.1)
    unfold paidRelaxation
    omega

theorem viable_head_exact_decrease {g : Edges} {b : Block} {d k : Nat} (fixed : Tie.pick g = none)
    (ok : Region g b d) (margin : SurplusAtLeast g d) (charge : b.2.2.length ≤ k)
    (viable : relaxation (drop g b.2.2) ≤ 2*(k-b.2.2.length)) :
    slack (drop g b.2.2,k-b.2.2.length)+d = slack (g,k) := by
  have equality := head_branch_exact_relaxation ok margin
  rw [← relaxation_at_fixed fixed] at equality
  unfold slack paidRelaxation at *
  dsimp only
  omega

theorem viable_side_decrease {g : Edges} {b : Block} {d k : Nat} (fixed : Tie.pick g = none)
    (ok : Region g b d) (margin : SurplusAtLeast g d) (charge : b.2.1.length ≤ k)
    (viable : relaxation (drop g b.2.1) ≤ 2*(k-b.2.1.length)) :
    slack (drop g b.2.1,k-b.2.1.length)+min b.2.1.length d ≤ slack (g,k) := by
  apply viable_branch_slack charge viable
  rw [relaxation_at_fixed fixed]
  exact (side_branch_relaxation_bounds ok margin).1

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold
