import ResidualProbeSharedSeedPairDoubleCoverRegionAbsorb

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold

open Pivot (drop)
open Tie.FixedPoint (Adjoins)

theorem head_member_has_side_neighbor {g : Edges} {b : Block} {d x : Nat} (ok : Region g b d)
    (margin : SurplusAtLeast g d) (head : x ∈ b.2.2) : ∃ v ∈ b.2.1, Adjoins g v x := by
  by_contra missing
  let I := b.2.1.toFinset
  let H := b.2.2.toFinset
  let shorter := H.erase x
  have sideNonempty : I.Nonempty := ⟨b.1,List.mem_toFinset.mpr ok.anchor⟩
  have bound : I.card+d ≤ shorter.card := by
    refine margin sideNonempty
      (fun _ h => List.mem_toFinset.mpr (ok.sideLive (List.mem_toFinset.mp h)))
      (fun _ h => List.mem_toFinset.mpr (ok.headLive (List.mem_toFinset.mp (Finset.mem_of_mem_erase h))))
      (ok.apart.mono (fun _ h => h) (Finset.erase_subset _ _)) ?_
    intro e present
    obtain ⟨left,right⟩ := ok.links e present
    constructor
    · intro hi
      have member := List.mem_toFinset.mp hi
      refine Finset.mem_erase.mpr ⟨fun same => ?_,List.mem_toFinset.mpr (left member)⟩
      exact missing ⟨e.1,member,.inl (same ▸ present)⟩
    · intro hi
      have member := List.mem_toFinset.mp hi
      refine Finset.mem_erase.mpr ⟨fun same => ?_,List.mem_toFinset.mpr (right member)⟩
      exact missing ⟨e.2,member,.inr (same ▸ present)⟩
  have countI : I.card = b.2.1.length := List.toFinset_card_of_nodup ok.sideUnique
  have countH : H.card = b.2.1.length+d := (List.toFinset_card_of_nodup ok.headUnique).trans ok.headLength
  have loss : shorter.card+1 = H.card := Finset.card_erase_add_one (List.mem_toFinset.mpr head)
  omega

theorem larger_side_produces_tight {g : Edges} {b c : Block} {d : Nat}
    (base : Region g b d) (extended : Region g c d) (margin : SurplusAtLeast g d)
    (sideIn : b.2.1.toFinset ⊆ c.2.1.toFinset)
    (larger : (c.2.1.toFinset \ b.2.1.toFinset).Nonempty) :
    Tie.Tight (drop g b.2.2) (c.2.1.toFinset \ b.2.1.toFinset) (c.2.2.toFinset \ b.2.2.toFinset) := by
  let I := b.2.1.toFinset
  let H := b.2.2.toFinset
  let biggerSide := c.2.1.toFinset
  let biggerHead := c.2.2.toFinset
  let addedSide := biggerSide \ I
  let addedHead := biggerHead \ H
  let r := drop g b.2.2
  have headIn : H ⊆ biggerHead := by
    intro x hx
    obtain ⟨v,hv,related⟩ := head_member_has_side_neighbor base margin (List.mem_toFinset.mp hx)
    have member := List.mem_toFinset.mp (sideIn (List.mem_toFinset.mpr hv))
    exact List.mem_toFinset.mpr (related.elim (fun h => (extended.links _ h).1 member)
      (fun h => (extended.links _ h).2 member))
  have names := (head_child_names base margin).1
  have keepSide : addedSide ⊆ (vertices r).toFinset := by
    rw [names]
    intro x hx
    obtain ⟨hi,old⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (extended.sideLive (List.mem_toFinset.mp hi)),fun used => ?_⟩
    exact (Finset.mem_union.mp used).elim old (fun prior => Finset.disjoint_left.mp extended.apart hi (headIn prior))
  have keepHead : addedHead ⊆ (vertices r).toFinset := by
    rw [names]
    intro x hx
    obtain ⟨hh,old⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (extended.headLive (List.mem_toFinset.mp hh)),fun used => ?_⟩
    exact (Finset.mem_union.mp used).elim (fun prior => Finset.disjoint_left.mp extended.apart (sideIn prior) hh) old
  refine ⟨larger,keepSide,keepHead,extended.apart.mono Finset.sdiff_subset Finset.sdiff_subset,?_,?_⟩
  · intro e present
    obtain ⟨original,leftFree,rightFree⟩ := Pivot.drop_iff.mp present
    obtain ⟨left,right⟩ := extended.links e original
    exact ⟨fun hi => Finset.mem_sdiff.mpr
        ⟨List.mem_toFinset.mpr (left (List.mem_toFinset.mp (Finset.mem_sdiff.mp hi).1)),fun hx => rightFree (List.mem_toFinset.mp hx)⟩,
      fun hi => Finset.mem_sdiff.mpr
        ⟨List.mem_toFinset.mpr (right (List.mem_toFinset.mp (Finset.mem_sdiff.mp hi).1)),fun hx => leftFree (List.mem_toFinset.mp hx)⟩⟩
  · have iCount : I.card = b.2.1.length := List.toFinset_card_of_nodup base.sideUnique
    have hCount : H.card = b.2.2.length := List.toFinset_card_of_nodup base.headUnique
    have cCount : biggerSide.card = c.2.1.length := List.toFinset_card_of_nodup extended.sideUnique
    have dCount : biggerHead.card = c.2.2.length := List.toFinset_card_of_nodup extended.headUnique
    have sidePartition := Finset.card_sdiff_add_card_inter biggerSide I
    have headPartition := Finset.card_sdiff_add_card_inter biggerHead H
    rw [Finset.inter_eq_right.mpr sideIn,iCount,cCount] at sidePartition
    rw [Finset.inter_eq_right.mpr headIn,hCount,dCount] at headPartition
    change addedSide.card+b.2.1.length = c.2.1.length at sidePartition
    change addedHead.card+b.2.2.length = c.2.2.length at headPartition
    have first := base.headLength
    have second := extended.headLength
    change addedHead.card ≤ addedSide.card
    omega

theorem fixed_head_iff_maximal_side {g : Edges} {b : Block} {d : Nat}
    (base : Region g b d) (margin : SurplusAtLeast g d) :
    Tie.pick (drop g b.2.2) = none ↔
      ¬∃ c, Region g c d ∧ b.2.1.toFinset ⊆ c.2.1.toFinset ∧ (c.2.1.toFinset \ b.2.1.toFinset).Nonempty := by
  constructor
  · intro fixed
    rintro ⟨c,extended,included,larger⟩
    exact (Tie.pick_none_tight _).mp fixed ⟨_,_,larger_side_produces_tight base extended margin included larger⟩
  · intro maximal
    apply (Tie.pick_none_tight _).mpr
    rintro ⟨i,h,tight⟩
    obtain ⟨tail,zero⟩ := zero_region_of_tight (head_child_names base margin).2 tight
    have extended := absorb_region base zero
    refine maximal ⟨absorb b tail,extended,?_,?_⟩
    · intro x hx
      exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx))
    · exact ⟨tail.1,Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.mem_append_right _ zero.anchor),
        fun former => side_absent_after_head base (List.mem_toFinset.mp former) (zero.sideLive zero.anchor)⟩⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold
