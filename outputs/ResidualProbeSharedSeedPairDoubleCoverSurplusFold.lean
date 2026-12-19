import ResidualProbeSharedSeedPairDoubleCoverBranchNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold

open Pivot (drop Exact)

abbrev Block := Nat × List Nat × List Nat

structure Good (g : Edges) (b : Block) : Prop where
  anchor : b.1 ∈ b.2.1
  sideUnique : b.2.1.Nodup
  headUnique : b.2.2.Nodup
  sideLive : b.2.1 ⊆ vertices g
  headLive : b.2.2 ⊆ vertices g
  apart : Disjoint b.2.1.toFinset b.2.2.toFinset
  links : ∀ e ∈ g, (e.1 ∈ b.2.1 → e.2 ∈ b.2.2) ∧ (e.2 ∈ b.2.1 → e.1 ∈ b.2.2)
  oneExtra : b.2.2.length = b.2.1.length+1

structure Region (g : Edges) (b : Block) (margin : Nat) : Prop where
  anchor : b.1 ∈ b.2.1
  sideUnique : b.2.1.Nodup
  headUnique : b.2.2.Nodup
  sideLive : b.2.1 ⊆ vertices g
  headLive : b.2.2 ⊆ vertices g
  apart : Disjoint b.2.1.toFinset b.2.2.toFinset
  links : ∀ e ∈ g, (e.1 ∈ b.2.1 → e.2 ∈ b.2.2) ∧ (e.2 ∈ b.2.1 → e.1 ∈ b.2.2)
  headLength : b.2.2.length = b.2.1.length+margin

theorem Good.toRegion {g : Edges} {b : Block} (ok : Good g b) : Region g b 1 :=
  ⟨ok.anchor,ok.sideUnique,ok.headUnique,ok.sideLive,ok.headLive,ok.apart,ok.links,ok.oneExtra⟩

def rename (b : Block) (x : Nat) : Nat := if b.2.2.contains x then b.1 else x

def fold (g : Edges) (b : Block) : Edges :=
  (drop g b.2.1).map fun e => (rename b e.1,rename b e.2)

theorem missing_side_cost {g : Edges} {b : Block} {s : Nat} (ok : Region g b s)
    (strict : SurplusAtLeast g s) {t : Finset Nat} (covers : edgeCover g t)
    (misses : (b.2.1.toFinset \ t).Nonempty) :
    b.2.1.length+s ≤ (t ∩ (b.2.1.toFinset ∪ b.2.2.toFinset)).card := by
  let I := b.2.1.toFinset
  let H := b.2.2.toFinset
  let usedSide := I ∩ t
  let usedHead := H ∩ t
  have localEq : t ∩ (I ∪ H) = usedSide ∪ usedHead := by
    ext x
    simp only [usedSide,usedHead,Finset.mem_inter,Finset.mem_union]
    tauto
  have disjoint : Disjoint usedSide usedHead := ok.apart.mono Finset.inter_subset_left Finset.inter_subset_left
  have paid : (t ∩ (I ∪ H)).card = usedSide.card+usedHead.card := by
    rw [localEq,Finset.card_union_of_disjoint disjoint]
  have sideCount : I.card = b.2.1.length := List.toFinset_card_of_nodup ok.sideUnique
  have partition : (I \ t).card+usedSide.card = I.card := Finset.card_sdiff_add_card_inter I t
  have atLeast : (I \ t).card+s ≤ usedHead.card := by
    refine strict misses
      (fun _ h => List.mem_toFinset.mpr (ok.sideLive (List.mem_toFinset.mp (Finset.mem_sdiff.mp h).1)))
      (fun _ h => List.mem_toFinset.mpr (ok.headLive (List.mem_toFinset.mp (Finset.mem_inter.mp h).1)))
      (ok.apart.mono Finset.sdiff_subset Finset.inter_subset_left) ?_
    intro e he
    obtain ⟨forward,backward⟩ := ok.links e he
    exact ⟨fun h => Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr (forward (List.mem_toFinset.mp (Finset.mem_sdiff.mp h).1)),
          (covers e he).resolve_left (Finset.mem_sdiff.mp h).2⟩,
      fun h => Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr (backward (List.mem_toFinset.mp (Finset.mem_sdiff.mp h).1)),
          (covers e he).resolve_right (Finset.mem_sdiff.mp h).2⟩⟩
  change b.2.1.length+s ≤ (t ∩ (I ∪ H)).card
  omega

private theorem region_count {g : Edges} {b : Block} (ok : Good g b)
    (strict : SurplusAtLeast g 1) {t : Finset Nat} (covers : edgeCover g t) :
    b.2.1.length + (if (b.2.2.toFinset ∩ t).Nonempty then 1 else 0) ≤
      (t ∩ (b.2.1.toFinset ∪ b.2.2.toFinset)).card := by
  classical
  let I := b.2.1.toFinset
  let H := b.2.2.toFinset
  let omitted := I \ t
  let usedSide := I ∩ t
  let usedHead := H ∩ t
  have localEq : t ∩ (I ∪ H) = usedSide ∪ usedHead := by
    ext x
    simp only [usedSide,usedHead,Finset.mem_inter,Finset.mem_union]
    tauto
  have separated : Disjoint usedSide usedHead :=
    ok.apart.mono Finset.inter_subset_left Finset.inter_subset_left
  have paid : (t ∩ (I ∪ H)).card = usedSide.card+usedHead.card := by
    rw [localEq,Finset.card_union_of_disjoint separated]
  have sideCount : I.card = b.2.1.length := List.toFinset_card_of_nodup ok.sideUnique
  have partition : omitted.card + usedSide.card = I.card := Finset.card_sdiff_add_card_inter I t
  by_cases misses : omitted.Nonempty
  · have bound := missing_side_cost ok.toRegion strict covers misses
    change b.2.1.length + (if usedHead.Nonempty then 1 else 0) ≤ (t ∩ (I ∪ H)).card
    by_cases used : usedHead.Nonempty
    · rw [ite_eq_left used]
      exact bound
    · rw [ite_eq_right used]
      exact (Nat.le_succ _).trans bound
  · have zero : omitted.card = 0 := Nat.eq_zero_of_not_pos (fun h => misses (Finset.card_pos.mp h))
    change b.2.1.length + (if usedHead.Nonempty then 1 else 0) ≤ (t ∩ (I ∪ H)).card
    by_cases used : usedHead.Nonempty
    · have positive := Finset.card_pos.mpr used
      rw [ite_eq_left used,paid]
      omega
    · rw [ite_eq_right used,paid]
      omega

theorem forward_cover {g : Edges} {b : Block} (ok : Good g b) (strict : SurplusAtLeast g 1)
    {t : Finset Nat} (covers : edgeCover g t) :
    ∃ r : Finset Nat, edgeCover (fold g b) r ∧ b.2.1.length+r.card ≤ t.card := by
  classical
  let I := b.2.1.toFinset
  let H := b.2.2.toFinset
  let remains := t \ (I ∪ H)
  let r := if (H ∩ t).Nonempty then insert b.1 remains else remains
  have rIncludes : remains ⊆ r := by
    intro x hx
    by_cases used : (H ∩ t).Nonempty <;> simp [r,used,hx]
  have respect {x : Nat} (notSide : x ∉ b.2.1) (picked : x ∈ t) : rename b x ∈ r := by
    by_cases head : x ∈ b.2.2
    · have used : (H ∩ t).Nonempty := ⟨x,Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr head,picked⟩⟩
      simp [rename,head,r,used]
    · have outside : x ∉ I ∪ H := by simp [I,H,notSide,head]
      simpa [rename,head] using rIncludes (Finset.mem_sdiff.mpr ⟨picked,outside⟩)
  refine ⟨r,?_,?_⟩
  · intro edge used
    obtain ⟨e,kept,rfl⟩ := List.mem_map.mp used
    obtain ⟨present,left,right⟩ := Pivot.drop_iff.mp kept
    exact (covers _ present).imp (respect left) (respect right)
  · have size := region_count ok strict covers
    have partition : remains.card+(t ∩ (I ∪ H)).card = t.card := Finset.card_sdiff_add_card_inter t _
    change b.2.1.length+(if (H ∩ t).Nonempty then 1 else 0) ≤ (t ∩ (I ∪ H)).card at size
    by_cases used : (H ∩ t).Nonempty
    · have cnt := Finset.card_insert_le b.1 remains
      simp only [r,ite_eq_left used] at ⊢
      rw [ite_eq_left used] at size
      omega
    · simp only [r,ite_eq_right used] at ⊢
      rw [ite_eq_right used] at size
      omega

theorem backward_cover {g : Edges} {b : Block} (ok : Good g b)
    {r : Finset Nat} (covers : edgeCover (fold g b) r) :
    ∃ t : Finset Nat, edgeCover g t ∧ t ⊆ (vertices g).toFinset ∧ t.card ≤ b.2.1.length+r.card := by
  classical
  let I := b.2.1.toFinset
  let H := b.2.2.toFinset
  let outside := (r ∩ (vertices g).toFinset) \ (I ∪ H)
  let t := outside ∪ (if b.1 ∈ r then H else I)
  have sideLive : I ⊆ (vertices g).toFinset := fun _ h => List.mem_toFinset.mpr (ok.sideLive (List.mem_toFinset.mp h))
  have headLive : H ⊆ (vertices g).toFinset := fun _ h => List.mem_toFinset.mpr (ok.headLive (List.mem_toFinset.mp h))
  have outsideLive : outside ⊆ (vertices g).toFinset := Finset.sdiff_subset.trans Finset.inter_subset_right
  have route {x : Nat} (active : x ∈ vertices g) (notSide : x ∉ b.2.1) (used : rename b x ∈ r) : x ∈ t := by
    by_cases head : x ∈ b.2.2
    · have anchorSelected : b.1 ∈ r := by simpa [rename,head] using used
      exact Finset.mem_union_right _ (by simpa only [ite_eq_left anchorSelected] using (List.mem_toFinset.mpr head : x ∈ H))
    · have outsideRegion : x ∉ I ∪ H := by simp [I,H,notSide,head]
      have xPaid : x ∈ r := by simpa [rename,head] using used
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_inter.mpr ⟨xPaid,List.mem_toFinset.mpr active⟩,outsideRegion⟩)
  refine ⟨t,?_,?_,?_⟩
  · intro e he
    obtain ⟨first,second⟩ := ok.links e he
    have localEdge {x y : Nat} (inSide : x ∈ b.2.1) (inHead : y ∈ b.2.2) : x ∈ t ∨ y ∈ t := by
      by_cases chosen : b.1 ∈ r
      · exact .inr (Finset.mem_union_right _
          (by simpa only [ite_eq_left chosen] using (List.mem_toFinset.mpr inHead : y ∈ H)))
      · exact .inl (Finset.mem_union_right _
          (by simpa only [ite_eq_right chosen] using (List.mem_toFinset.mpr inSide : x ∈ I)))
    by_cases a : e.1 ∈ b.2.1
    · exact localEdge a (first a)
    by_cases c : e.2 ∈ b.2.1
    · exact (localEdge c (second c)).symm
    have folded : (rename b e.1,rename b e.2) ∈ fold g b := List.mem_map.mpr ⟨e,Pivot.drop_iff.mpr ⟨he,a,c⟩,rfl⟩
    exact (covers _ folded).imp (route (vertices_iff.mpr ⟨e,he,.inl rfl⟩) a)
      (route (vertices_iff.mpr ⟨e,he,.inr rfl⟩) c)
  · refine Finset.union_subset outsideLive ?_
    by_cases chosen : b.1 ∈ r
    · simpa [chosen] using headLive
    · simpa [chosen] using sideLive
  · have countI : I.card = b.2.1.length := List.toFinset_card_of_nodup ok.sideUnique
    have countH : H.card = b.2.1.length+1 := (List.toFinset_card_of_nodup ok.headUnique).trans ok.oneExtra
    have outsideR : outside ⊆ r := Finset.sdiff_subset.trans Finset.inter_subset_left
    by_cases chosen : b.1 ∈ r
    · have outsideErase : outside ⊆ r.erase b.1 := by
        intro x hx
        refine Finset.mem_erase.mpr ⟨fun same => ?_,outsideR hx⟩
        exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ (List.mem_toFinset.mpr (same.symm ▸ ok.anchor)))
      have count := Finset.card_le_card outsideErase
      have one := Finset.card_erase_add_one chosen
      have size := Finset.card_union_le outside H
      change (outside ∪ (if b.1 ∈ r then H else I)).card ≤ _
      rw [ite_eq_left chosen]
      omega
    · have count := Finset.card_le_card outsideR
      have size := Finset.card_union_le outside I
      change (outside ∪ (if b.1 ∈ r then H else I)).card ≤ _
      rw [ite_eq_right chosen]
      omega

theorem fold_exact {g : Edges} {b : Block} (ok : Good g b) (strict : SurplusAtLeast g 1)
    {n : Nat} (rest : Exact (fold g b) n) : Exact g (b.2.1.length+n) := by
  obtain ⟨r,_,hit,count⟩ := rest.1
  obtain ⟨t,covers,inside,bound⟩ := backward_cover ok hit
  have lower (z : Finset Nat) (legal : edgeCover g z) : b.2.1.length+n ≤ z.card := by
    obtain ⟨s,hits,small⟩ := forward_cover ok strict legal
    exact (Nat.add_le_add_left (rest.2 s hits) _).trans small
  exact ⟨⟨t,inside,covers,Nat.le_antisymm (count ▸ bound) (lower t covers)⟩,lower⟩

theorem fold_budget_exact {g : Edges} {b : Block} (ok : Good g b) (strict : SurplusAtLeast g 1) (k : Nat) :
    Tie.FixedPoint.within (g,k) ↔ b.2.1.length ≤ k ∧
      Tie.FixedPoint.within (fold g b,k-b.2.1.length) := by
  obtain ⟨n,rest⟩ := Pendant.exact_exists (fold g b)
  rw [Pendant.within_cost (fold_exact ok strict rest),Pendant.within_cost rest]
  omega

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold
