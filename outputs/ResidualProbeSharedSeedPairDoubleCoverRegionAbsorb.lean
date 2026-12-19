import ResidualProbeSharedSeedPairDoubleCoverRegionPipeline

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold

open Pivot (drop drop_iff)
open Tie.FixedPoint (Adjoins)

theorem drop_twice (g : Edges) (a b : List Nat) : drop (drop g a) b = drop g (a ++ b) := by
  unfold drop
  rw [List.filter_filter]
  apply List.filter_congr
  intro e _
  simp only [List.contains_append]
  cases a.contains e.1 <;> cases a.contains e.2 <;> cases b.contains e.1 <;> cases b.contains e.2 <;> rfl

theorem head_child_names {g : Edges} {b : Block} {d : Nat} (ok : Region g b d)
    (margin : SurplusAtLeast g d) :
    (vertices (drop g b.2.2)).toFinset =
      (vertices g).toFinset \ (b.2.1.toFinset ∪ b.2.2.toFinset) ∧
    relaxation (drop g b.2.2) = (vertices (drop g b.2.2)).length := by
  let I := b.2.1.toFinset
  let H := b.2.2.toFinset
  let r := drop g b.2.2
  let U := (vertices r).toFinset
  let V := (vertices g).toFinset
  have localIn : I ∪ H ⊆ V := Finset.union_subset
    (fun _ hx => List.mem_toFinset.mpr (ok.sideLive (List.mem_toFinset.mp hx)))
    (fun _ hx => List.mem_toFinset.mpr (ok.headLive (List.mem_toFinset.mp hx)))
  have included : U ⊆ V \ (I ∪ H) := by
    intro x hx
    have live := List.mem_toFinset.mp hx
    refine Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (drop_vertex_names live).1,fun used => ?_⟩
    exact (Finset.mem_union.mp used).elim
      (fun h => side_absent_after_head ok (List.mem_toFinset.mp h) live)
      (fun h => (drop_vertex_names live).2 (List.mem_toFinset.mp h))
  have compare := Finset.card_le_card included
  have countI : I.card = b.2.1.length := List.toFinset_card_of_nodup ok.sideUnique
  have countH : H.card = b.2.2.length := List.toFinset_card_of_nodup ok.headUnique
  have countU : U.card = (vertices r).length := List.toFinset_card_of_nodup (List.nodup_dedup _)
  have countV : V.card = (vertices g).length := List.toFinset_card_of_nodup (List.nodup_dedup _)
  have area : (I ∪ H).card = b.2.1.length+b.2.2.length := by
    rw [Finset.card_union_of_disjoint ok.apart,countI,countH]
  have partition := Finset.card_sdiff_add_card_inter V (I ∪ H)
  rw [Finset.inter_eq_right.mpr localIn,area,countV] at partition
  have upper := relaxation_le_active r
  have widths := ok.headLength
  have price : 2*b.2.2.length+relaxation r = (vertices g).length+d := head_branch_exact_relaxation ok margin
  change U = V \ (I ∪ H) ∧ relaxation r = (vertices r).length
  refine ⟨Finset.eq_of_subset_of_card_le included ?_,?_⟩
  · omega
  · omega

theorem full_relaxation_has_nonnegative_surplus {g : Edges}
    (full : relaxation g = (vertices g).length) : SurplusAtLeast g 0 := by
  apply margin_from_omissions
  intro v live noLoop
  obtain ⟨t,_,hit,_,size⟩ := (omission_exact noLoop).1
  have lower := (relaxation_exact g).2 _ hit
  rw [full,size] at lower
  simpa only [Nat.add_zero] using lower

theorem zero_region_of_tight {g : Edges} {i h : Finset Nat}
    (full : relaxation g = (vertices g).length) (tight : Tie.Tight g i h) : ∃ b, Region g b 0 := by
  obtain ⟨nonempty,iIn,hIn,apart,links,small⟩ := tight
  obtain ⟨a,used⟩ := nonempty
  have large := (full_relaxation_has_nonnegative_surplus full) ⟨a,used⟩ iIn hIn apart links
  refine ⟨(a,i.toList,h.toList),⟨by simpa using used,Finset.nodup_toList _,Finset.nodup_toList _,?_,?_,?_,?_,?_⟩⟩
  · intro x hx
    exact List.mem_toFinset.mp (iIn (by simpa using hx))
  · intro x hx
    exact List.mem_toFinset.mp (hIn (by simpa using hx))
  · simpa using apart
  · intro e he
    simpa using links e he
  · simp only [Finset.length_toList,Nat.add_zero]
    omega

theorem tight_of_zero_region {g : Edges} {b : Block} (ok : Region g b 0) :
    Tie.Tight g b.2.1.toFinset b.2.2.toFinset := by
  refine ⟨⟨_,List.mem_toFinset.mpr ok.anchor⟩,fun _ h => List.mem_toFinset.mpr (ok.sideLive (List.mem_toFinset.mp h)),
    fun _ h => List.mem_toFinset.mpr (ok.headLive (List.mem_toFinset.mp h)),ok.apart,?_,?_⟩
  · intro e he
    obtain ⟨left,right⟩ := ok.links e he
    exact ⟨fun h => List.mem_toFinset.mpr (left (List.mem_toFinset.mp h)),
      fun h => List.mem_toFinset.mpr (right (List.mem_toFinset.mp h))⟩
  · rw [List.toFinset_card_of_nodup ok.headUnique,List.toFinset_card_of_nodup ok.sideUnique,ok.headLength]
    exact le_rfl

theorem no_zero_region_iff_pins_stop {g : Edges} (full : relaxation g = (vertices g).length) :
    (¬∃ b, Region g b 0) ↔ Tie.pick g = none := by
  rw [Tie.pick_none_tight]
  exact ⟨fun no ⟨_,_,t⟩ => no (zero_region_of_tight full t),fun no ⟨b,shape⟩ => no ⟨_,_,tight_of_zero_region shape⟩⟩

def absorb (b c : Block) : Block := (b.1,b.2.1 ++ c.2.1,b.2.2 ++ c.2.2)

theorem absorb_region {g : Edges} {b c : Block} {d : Nat} (ok : Region g b d)
    (tail : Region (drop g b.2.2) c 0) : Region g (absorb b c) d := by
  have away {v : Nat} (live : v ∈ vertices (drop g b.2.2)) : v ∉ b.2.1 ∧ v ∉ b.2.2 :=
    ⟨fun member => side_absent_after_head ok member live,(drop_vertex_names live).2⟩
  have sideAcross : ∀ x ∈ b.2.1, x ∉ c.2.1 := fun x old new => (away (tail.sideLive new)).1 old
  have headAcross : ∀ x ∈ b.2.2, x ∉ c.2.2 := fun x old new => (away (tail.headLive new)).2 old
  have oldHeadLens := ok.headLength
  have newHeadLens := tail.headLength
  refine ⟨List.mem_append_left _ ok.anchor,?_,?_,?_,?_,?_,?_,?_⟩
  · exact List.nodup_append.mpr ⟨ok.sideUnique,tail.sideUnique,fun _ old _ new eq => sideAcross _ old (eq.symm ▸ new)⟩
  · exact List.nodup_append.mpr ⟨ok.headUnique,tail.headUnique,fun _ old _ new eq => headAcross _ old (eq.symm ▸ new)⟩
  · intro x hx
    exact (List.mem_append.mp hx).elim (fun h => ok.sideLive h) (fun h => (drop_vertex_names (tail.sideLive h)).1)
  · intro x hx
    exact (List.mem_append.mp hx).elim (fun h => ok.headLive h) (fun h => (drop_vertex_names (tail.headLive h)).1)
  · apply Finset.disjoint_left.mpr
    intro x i h
    rcases List.mem_append.mp (List.mem_toFinset.mp i) with iOld | iNew <;>
      rcases List.mem_append.mp (List.mem_toFinset.mp h) with hOld | hNew
    · exact Finset.disjoint_left.mp ok.apart (List.mem_toFinset.mpr iOld) (List.mem_toFinset.mpr hOld)
    · exact (away (tail.headLive hNew)).1 iOld
    · exact (away (tail.sideLive iNew)).2 hOld
    · exact Finset.disjoint_left.mp tail.apart (List.mem_toFinset.mpr iNew) (List.mem_toFinset.mpr hNew)
  · intro e present
    have both := ok.links e present
    constructor
    · intro atSide
      rcases List.mem_append.mp atSide with old | added
      · exact List.mem_append_left _ (both.1 old)
      · by_cases former : e.2 ∈ b.2.2
        · exact List.mem_append_left _ former
        · exact List.mem_append_right _ ((tail.links _ (drop_iff.mpr ⟨present,(away (tail.sideLive added)).2,former⟩)).1 added)
    · intro atSide
      rcases List.mem_append.mp atSide with old | added
      · exact List.mem_append_left _ (both.2 old)
      · by_cases former : e.1 ∈ b.2.2
        · exact List.mem_append_left _ former
        · exact List.mem_append_right _ ((tail.links _ (drop_iff.mpr ⟨present,former,(away (tail.sideLive added)).2⟩)).2 added)
  · simp only [absorb,List.length_append] at ⊢
    omega

theorem zero_head_is_persistent {g : Edges} {b : Block} (full : relaxation g = (vertices g).length)
    (ok : Region g b 0) (k : Nat) : Tie.FixedPoint.within (g,k) ↔
      b.2.2.length ≤ k ∧ Tie.FixedPoint.within (drop g b.2.2,k-b.2.2.length) := by
  let I := b.2.1.toFinset
  let H := b.2.2.toFinset
  let V := (vertices g).toFinset
  let L := V \ I
  let s := packed L H
  have iIn : I ⊆ V := fun _ hx => List.mem_toFinset.mpr (ok.sideLive (List.mem_toFinset.mp hx))
  have hIn : H ⊆ V := fun _ hx => List.mem_toFinset.mpr (ok.headLive (List.mem_toFinset.mp hx))
  have inside : s ⊆ (vertices (lifted g)).toFinset := Tie.tight_copies Finset.sdiff_subset hIn
  have cover : edgeCover (lifted g) s := by
    apply packed_cover.mpr
    intro e edge
    have route {x y : Nat} (live : x ∈ vertices g) (adjacentSide : x ∈ b.2.1 → y ∈ b.2.2) :
        x ∈ L ∨ y ∈ H := by
      by_cases atSide : x ∈ b.2.1
      · exact .inr (List.mem_toFinset.mpr (adjacentSide atSide))
      · exact .inl (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr live,fun h => atSide (List.mem_toFinset.mp h)⟩)
    exact ⟨route (vertices_iff.mpr ⟨e,edge,.inl rfl⟩) (ok.links e edge).1,
      route (vertices_iff.mpr ⟨e,edge,.inr rfl⟩) (ok.links e edge).2⟩
  have price : s.card = relaxation g := by
    have equal : H.card = I.card := by
      rw [List.toFinset_card_of_nodup ok.headUnique,List.toFinset_card_of_nodup ok.sideUnique,ok.headLength,Nat.add_zero]
    have partition := Finset.card_sdiff_add_card_inter V I
    rw [Finset.inter_eq_right.mpr iIn] at partition
    change s.card = _
    calc
      s.card = L.card+H.card := packed_card _ _
      _ = V.card := equal.symm ▸ partition
      _ = relaxation g := (List.toFinset_card_of_nodup (List.nodup_dedup _)).trans full.symm
  have best : Optimal g s := ⟨inside,cover,fun t hit => by rw [price]; exact (relaxation_exact g).2 t hit⟩
  have pins : H ⊆ both g s := by
    intro v h
    have chosen : v ∈ L := Finset.mem_sdiff.mpr ⟨hIn h,fun used => Finset.disjoint_left.mp ok.apart used h⟩
    refine Tie.both_mem.mpr ⟨List.mem_toFinset.mp (hIn h),fun x used => ?_⟩
    have cases : x = leftCopy v ∨ x = rightCopy v := by simpa [Tie.copies] using List.mem_toFinset.mp used
    rcases cases with rfl | rfl
    · exact left_mem.mpr chosen
    · exact right_mem.mpr h
  rw [← force_budget ok.headUnique ok.headLive]
  constructor
  · rintro ⟨t,hit,limit⟩
    obtain ⟨w,works,keeps,valid⟩ := Tie.repair_cover best hit
    exact ⟨w,works,pins.trans keeps,valid.trans limit⟩
  · rintro ⟨w,works,_,limit⟩
    exact ⟨w,works,limit⟩

theorem absorbed_head_equivalent {g : Edges} {b c : Block} {d k : Nat} (ok : Region g b d)
    (margin : SurplusAtLeast g d) (extra : Region (drop g b.2.2) c 0) :
    (b.2.2.length ≤ k ∧ Tie.FixedPoint.within (drop g b.2.2,k-b.2.2.length)) ↔
    ((absorb b c).2.2.length ≤ k ∧ Tie.FixedPoint.within (drop g (absorb b c).2.2,k-(absorb b c).2.2.length)) := by
  have profile := (head_child_names ok margin).2
  rw [zero_head_is_persistent profile extra]
  simp only [absorb,List.length_append,drop_twice,Nat.sub_sub]
  constructor
  · rintro ⟨paid,also,hit⟩
    exact ⟨by omega,hit⟩
  · rintro ⟨paid,hit⟩
    exact ⟨by omega,by omega,hit⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold
