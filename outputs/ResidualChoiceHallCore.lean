import Mathlib.Combinatorics.Hall.Finite
import ResidualChoiceCapacityTransversal

/-! Maximum-deficit row sets contain every double use in a minimum-exception solution. -/
namespace CanonicalResidual.ChoiceCapacity.HallCore

open Finset BigOperators

section FiniteRows

variable {I C : Type} [DecidableEq I] [DecidableEq C]

def neighbors (t : I → Finset C) (rows : Finset I) : Finset C := rows.biUnion t

def gap (t : I → Finset C) (rows : Finset I) : Int := (rows.card : Int) - (neighbors t rows).card

def Maximum (t : I → Finset C) (d : Int) : Prop :=
  (∀ rows, gap t rows ≤ d) ∧ ∃ rows, gap t rows = d

theorem neighbors_union (t : I → Finset C) (s u : Finset I) :
    neighbors t (s ∪ u) = neighbors t s ∪ neighbors t u := by
  ext c
  simp only [neighbors,mem_biUnion,mem_union]
  constructor
  · rintro ⟨i,hit,used⟩
    exact hit.imp (fun h => ⟨i,h,used⟩) (fun h => ⟨i,h,used⟩)
  · rintro (⟨i,h,used⟩ | ⟨i,h,used⟩)
    · exact ⟨i,Or.inl h,used⟩
    · exact ⟨i,Or.inr h,used⟩

theorem gap_supermodular (t : I → Finset C) (s u : Finset I) :
    gap t s + gap t u ≤ gap t (s ∪ u) + gap t (s ∩ u) := by
  have inside : neighbors t (s ∩ u) ⊆ neighbors t s ∩ neighbors t u := by
    intro c hc
    obtain ⟨i,there,used⟩ := mem_biUnion.mp hc
    obtain ⟨left,right⟩ := mem_inter.mp there
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,left,used⟩,mem_biUnion.mpr ⟨i,right,used⟩⟩
  have count := card_le_card inside
  have rows := card_union_add_card_inter s u
  have labels := card_union_add_card_inter (neighbors t s) (neighbors t u)
  simp only [gap,neighbors_union]
  omega

theorem max_inter {t : I → Finset C} {d : Int} (bound : ∀ s, gap t s ≤ d)
    {s u : Finset I} (hs : gap t s = d) (hu : gap t u = d) : gap t (s ∩ u) = d := by
  have super := gap_supermodular t s u
  have left := bound (s ∪ u)
  have right := bound (s ∩ u)
  omega

theorem exists_least {t : I → Finset C} {d : Int} (maximum : Maximum t d) :
    ∃ s, gap t s = d ∧ ∀ u, gap t u = d → s ⊆ u := by
  classical
  let realized (n : Nat) := ∃ s : Finset I, gap t s = d ∧ s.card = n
  have someSize : ∃ n, realized n := by
    obtain ⟨s,atMax⟩ := maximum.2
    exact ⟨_,s,atMax,rfl⟩
  obtain ⟨s,hs,size⟩ := Nat.find_spec someSize
  refine ⟨s,hs,fun u hu => ?_⟩
  have intersection := max_inter maximum.1 hs hu
  have smaller := Nat.find_min' someSize (show realized (s ∩ u).card from ⟨s ∩ u,intersection,rfl⟩)
  have same : s ∩ u = s := eq_of_subset_of_card_le inter_subset_left (size.symm ▸ smaller)
  rw [← same]
  exact inter_subset_right

theorem outside_matching [Finite I] {t : I → Finset C} {d : Int} (upper : ∀ u, gap t u ≤ d)
    {s : Finset I} (maximal : gap t s = d) :
    ∃ f : {i : I // i ∉ s} → C, Function.Injective f ∧ ∀ i, f i ∈ t i.val \ neighbors t s := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun i : {i : I // i ∉ s} => t i.val \ neighbors t s)).mp
  intro u
  let outside := u.image Subtype.val
  have same : u.biUnion (fun i : {i : I // i ∉ s} => t i.val \ neighbors t s) =
      neighbors t outside \ neighbors t s := by
    ext a
    simp only [mem_biUnion,mem_sdiff,neighbors,mem_image,outside]
    constructor
    · rintro ⟨i,hi,seen,away⟩
      exact ⟨⟨i.val,⟨i,hi,rfl⟩,seen⟩,away⟩
    · rintro ⟨⟨_,⟨i,hi,rfl⟩,seen⟩,away⟩
      exact ⟨i,hi,seen,away⟩
  have free : Disjoint s outside := disjoint_left.mpr (by
    intro i hi ho
    obtain ⟨j,_,rfl⟩ := mem_image.mp ho
    exact j.property hi)
  have rows : (s ∪ outside).card = s.card + u.card := by
    rw [card_union_of_disjoint free,show outside.card = u.card from card_image_of_injective _ Subtype.val_injective]
  have labels := card_sdiff_add_card (neighbors t outside) (neighbors t s)
  have bound := upper (s ∪ outside)
  rw [gap,neighbors_union,rows,union_comm (neighbors t s)] at bound
  rw [gap] at maximal
  rw [same]
  omega

end FiniteRows

section Repetitions

variable {I A C : Type} [Fintype I] [DecidableEq I] [DecidableEq C]

private theorem local_excess (p : System I A C) (pick : I → A) (s : Finset I)
    (cap : ∀ c, (fiber p pick c).card ≤ 2) :
    s.card - (s.image (p.color ∘ pick)).card =
      ((s.image (p.color ∘ pick)).filter (fun c => (s.filter (fun i => p.color (pick i) = c)).card = 2)).card := by
  classical
  let localSystem : System {i // i ∈ s} A C := ⟨fun i => p.offers i.val,p.color,p.conflict,p.withinColor⟩
  let localPick (i : {i // i ∈ s}) := pick i.val
  have localUsed : used localSystem localPick = s.image (p.color ∘ pick) := by
    ext c
    simp only [mem_used,mem_image,Function.comp_apply]
    exact ⟨fun ⟨i,h⟩ => ⟨i.val,i.property,h⟩,fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩⟩
  have localFiber (c : C) : (fiber localSystem localPick c).image Subtype.val =
      s.filter (fun i => p.color (pick i) = c) := by
    ext i
    simp only [fiber,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨j,h,eq⟩
      subst i
      exact ⟨j.property,h⟩
    · rintro ⟨hi,h⟩
      exact ⟨⟨i,hi⟩,h,rfl⟩
  have count (c : C) : (fiber localSystem localPick c).card = (s.filter (fun i => p.color (pick i) = c)).card := by
    rw [← localFiber c,card_image_of_injective _ Subtype.val_injective]
  have fits (c : C) : (fiber localSystem localPick c).card ≤ 2 := by
    rw [count]
    exact (card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)).trans (cap c)
  simpa only [Fintype.card_coe,localUsed,doubled,count] using excess_eq_doubled localSystem localPick fits

/-- Each color used twice in an optimal selection is used twice inside every maximum-deficit set. -/
theorem repeated_rows_inside (p : System I A C) (pick : I → A) (s : Finset I) (t : I → Finset C)
    (quota : gap t s = (doubled p pick).card)
    (available : ∀ i, p.color (pick i) ∈ t i)
    (cap : ∀ c, (fiber p pick c).card ≤ 2) {i : I} (two : p.color (pick i) ∈ doubled p pick) : i ∈ s := by
  classical
  let values := s.image (p.color ∘ pick)
  let inRow (c : C) := s.filter (fun j => p.color (pick j) = c)
  let repeated := values.filter (fun c => (inRow c).card = 2)
  have inside : values ⊆ neighbors t s := by
    intro c hc
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
    exact mem_biUnion.mpr ⟨j,hj,available j⟩
  have localSize : s.card - values.card = repeated.card := local_excess p pick s cap
  have enough := card_le_card inside
  have atLeast : (doubled p pick).card ≤ repeated.card := by
    unfold gap at quota
    omega
  have fiberSub (c : C) : inRow c ⊆ fiber p pick c := fun j hj =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
  have repeatedSub : repeated ⊆ doubled p pick := by
    intro c hc
    obtain ⟨whereUsed,cnt⟩ := mem_filter.mp hc
    obtain ⟨j,_,eq⟩ := mem_image.mp whereUsed
    have min := card_le_card (fiberSub c)
    have max := cap c
    exact mem_filter.mpr ⟨(mem_used p).mpr ⟨j,eq⟩,by omega⟩
  let c := p.color (pick i)
  have equal : repeated = doubled p pick := eq_of_subset_of_card_le repeatedSub atLeast
  have cTwice : c ∈ repeated := equal.symm ▸ two
  have full : fiber p pick c = inRow c :=
    (eq_of_subset_of_card_le (fiberSub c) ((mem_filter.mp cTwice).2.symm ▸ cap c)).symm
  have belongs : i ∈ fiber p pick c := mem_filter.mpr ⟨mem_univ _,rfl⟩
  exact (mem_filter.mp (full ▸ belongs)).1

end Repetitions

end CanonicalResidual.ChoiceCapacity.HallCore
