import ResidualCNFPinHall
import DistinctSupports

namespace CanonicalResidual.CNFPinHall

open Cslib.Logic.PL Finset DistinctSupports
open ConflictTransversal.ClassRelaxation (Color)
open ChoiceCapacity.HallCore (gap neighbors)
open ChoiceCapacity.Transversal.Deficit.HallProbe (colors)

private theorem strict_gap {I C : Type} [Fintype I] [DecidableEq I] [DecidableEq C]
    (t : I → Finset C) (width : ∀ i, (t i).card ≤ 3)
    (degree : ∀ c ∈ neighbors t univ, 4 ≤ (univ.filter fun i => c ∈ t i).card)
    {s : Finset I} (proper : s ≠ univ) : gap t s < gap t univ := by
  let owners (c : C) : Finset I := univ.filter fun i => c ∈ t i
  let lost := neighbors t univ \ neighbors t s
  let outside := univ \ s
  let block (c : C) := (owners c).image (Prod.mk c)
  let incidences := lost.biUnion block
  have lower : 4 * lost.card ≤ incidences.card := by
    have eq : incidences.card = ∑ c ∈ lost, (block c).card := by
      apply Finset.card_biUnion
      intro c _ d _ ne
      change Disjoint (block c) (block d)
      rw [Finset.disjoint_left]
      rintro e he hf
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨j,_,same⟩ := Finset.mem_image.mp hf
      exact ne (congrArg Prod.fst same).symm
    rw [eq]
    have point (c : C) (hc : c ∈ lost) : 4 ≤ (block c).card := by
      rw [show (block c).card = (owners c).card from
        Finset.card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2)]
      exact degree c (Finset.mem_sdiff.mp hc).1
    simpa [Nat.mul_comm] using Finset.sum_le_sum point
  let byRow (i : I) := (t i).image fun c => (c,i)
  have sub : incidences ⊆ outside.biUnion byRow := by
    intro e he
    obtain ⟨c,hc,hb⟩ := Finset.mem_biUnion.mp he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
    have used := (Finset.mem_filter.mp hi).2
    have notIn : i ∉ s := fun h => (Finset.mem_sdiff.mp hc).2
      (Finset.mem_biUnion.mpr ⟨i,h,used⟩)
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,notIn⟩,
      Finset.mem_image.mpr ⟨c,used,rfl⟩⟩
  have upper : incidences.card ≤ outside.card * 3 :=
    (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul _ _ _ (by
      intro i _
      exact Finset.card_image_le.trans (width i)))
  have pos : 0 < outside.card := Finset.card_pos.mpr (by
    change ((univ : Finset I) \ s).Nonempty
    rw [Finset.sdiff_nonempty]
    exact fun h => proper (Finset.Subset.antisymm (Finset.subset_univ _) h))
  have ss := Finset.card_sdiff_add_card_eq_card (s := s) (t := (univ : Finset I)) (Finset.subset_univ s)
  have ns : neighbors t s ⊆ neighbors t univ := by
    intro c hc
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hc
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hi⟩
  have nc := Finset.card_sdiff_add_card_eq_card ns
  change outside.card + s.card = (univ : Finset I).card at ss
  change lost.card + (neighbors t s).card = (neighbors t univ).card at nc
  unfold gap
  omega

def Dense (f : CNF Nat) : Prop :=
  ∀ v ∈ f.vars, 4 ≤ (f.toFinset.filter fun r => v ∈ support r).card

theorem trim_eq_of_dense (p : Problem) (width : ∀ r ∈ p.1, r.length ≤ 3)
    (dense : Dense p.1) : trim p = p.1 := by
  let t := colors (encode p)
  have small (i : Index p) : (t i).card ≤ 3 := by
    have sub : t i ⊆ (support (rowAt p i)).image Sum.inl := by
      intro c hc
      obtain ⟨v,rfl,_,b,hl⟩ := (row_color i c).mp hc
      exact Finset.mem_image.mpr ⟨v,support_mem.mpr ⟨(v,b),hl,rfl⟩,rfl⟩
    have bounded := List.toFinset_card_le ((rowAt p i).map Prod.fst)
    rw [List.length_map] at bounded
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans
      (bounded.trans (width _ (List.getElem_mem _))))
  have frequent (c : Color) (hc : c ∈ neighbors t univ) :
      4 ≤ (univ.filter fun i => c ∈ t i).card := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨v,rfl,free,b,used⟩ := (row_color i c).mp hi
    have live : v ∈ p.1.vars := CNF.mem_vars.mpr ⟨rowAt p i,List.getElem_mem _,b,used⟩
    have sub : p.1.toFinset.filter (fun r => v ∈ support r) ⊆
        (univ.filter fun j => Sum.inl v ∈ t j).image (rowAt p) := by
      intro r hr
      obtain ⟨listed,supported⟩ := Finset.mem_filter.mp hr
      obtain ⟨j,valid,eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp listed)
      let k : Index p := ⟨j,(encode_length p).symm ▸ valid⟩
      have same : rowAt p k = r := eq
      obtain ⟨⟨u,bit⟩,literal,hv⟩ := support_mem.mp supported
      change u = v at hv
      subst u
      have hit : Sum.inl v ∈ t k := (row_color k _).mpr ⟨v,rfl,free,bit,by rwa [same]⟩
      exact Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩,same⟩
    exact (dense v live).trans ((Finset.card_le_card sub).trans Finset.card_image_le)
  obtain ⟨d,s,upper,attains,_,indices_iff⟩ := index_characterization p
  have all : s = univ := by
    by_contra h
    have strict := strict_gap t small frequent h
    exact (not_lt_of_ge (upper univ)) (attains ▸ strict)
  unfold trim retain
  rw [List.filter_eq_self.mpr, List.zipIdx_map_fst]
  rintro ⟨r,j⟩ used
  obtain ⟨inside,_⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp used)
  let i : Index p := ⟨j,(encode_length p).symm ▸ inside⟩
  exact List.contains_iff_mem.mpr ((indices_iff i).mpr (all.symm ▸ Finset.mem_univ i))

end CanonicalResidual.CNFPinHall
