import ResidualColourLargeGirthTilePhases

namespace CanonicalResidual.ColourApexFold.LargeGirthPadding

open SquareParityPadding (Scoped Loopless original)
open TwoPortProjection (Phase interior interior_member)

private theorem private_edge_lifts {g : Graph} {i a b : Nat} (scope : Scoped g) (loopless : Loopless g)
    (hi : i < g.2.length) (ha : a < 23) (hb : b < 23) (apos : 0 < a) (asmall : a < 22)
    (edge : adjacent (pad g) (image g i a) (image g i b) = true) : adjacent fragment a b = true := by
  have high := (image_high_iff scope hi ha).mpr ⟨apos,asmall⟩
  obtain ⟨j,hj,u,v,hu,hv,localLink,first,last⟩ := link_cases edge
  obtain ⟨rfl,rfl⟩ := image_high_unique scope hi hj ha hu high first
  obtain rfl := image_injective scope loopless hi hb hv last
  exact localLink

private theorem no_links_between_terminals {a b : Nat} (left : a = 0 ∨ a = 22) (right : b = 0 ∨ b = 22) :
    adjacent fragment a b = false := by
  rcases left with rfl | rfl <;> rcases right with rfl | rfl <;> decide +kernel

theorem adjacent_image_exact {g : Graph} {i a b : Nat} (scope : Scoped g) (loopless : Loopless g)
    (hi : i < g.2.length) (ha : a < 23) (hb : b < 23) :
    adjacent (pad g) (image g i a) (image g i b) = adjacent fragment a b := by
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun edge => ?_,linked_image hi⟩
  by_cases aPriv : 0 < a ∧ a < 22
  · exact private_edge_lifts scope loopless hi ha hb aPriv.1 aPriv.2 edge
  by_cases bPriv : 0 < b ∧ b < 22
  · have reverse := (adjacent_symm (pad g) _ _).trans edge
    exact (adjacent_symm fragment _ _).trans (private_edge_lifts scope loopless hi hb ha bPriv.1 bPriv.2 reverse)
  · obtain ⟨j,hj,u,v,hu,hv,localLink,first,last⟩ := link_cases edge
    have lowA : image g i a < ApexLift.bound g := Nat.lt_of_not_ge (fun h => aPriv ((image_high_iff scope hi ha).mp h))
    have lowB : image g i b < ApexLift.bound g := Nat.lt_of_not_ge (fun h => bPriv ((image_high_iff scope hi hb).mp h))
    have uRoot := image_low_port scope hj hu (first ▸ lowA)
    have vRoot := image_low_port scope hj hv (last ▸ lowB)
    exact (Bool.false_ne_true ((no_links_between_terminals uRoot vRoot).symm.trans localLink)).elim

private def recover (g : Graph) (i x : Nat) : Nat :=
  if x = (original g i).1 then 0 else if x = (original g i).2 then 22 else x-offset g i+1

private theorem recover_image {g : Graph} {i a : Nat} (scope : Scoped g) (loopless : Loopless g)
    (hi : i < g.2.length) (ha : a < 23) : recover g i (image g i a) = a := by
  by_cases first : a = 0
  · subst a
    simp [recover,image_zero]
  by_cases second : a = 22
  · subst a
    have different := loopless _ (original_mem hi)
    simp [recover,image_last,different.symm]
  · obtain ⟨boundA,boundB⟩ := original_bound scope hi
    have high := (image_high_iff scope hi ha).mpr ⟨by omega,by omega⟩
    have noA : image g i a ≠ (original g i).1 := by omega
    have noB : image g i a ≠ (original g i).2 := by omega
    rw [recover,ite_eq_right noA,ite_eq_right noB,image_private (by omega) (by omega)]
    omega

theorem phase_image_exact {g h : Graph} {i : Nat} {r : List Nat} (scope : Scoped g) (loopless : Loopless g)
    (hi : i < g.2.length) (bounded : ∀ x ∈ r,x < 23)
    (listed : (interior h (original g i) (r.map (image g i))).1 ⊆ h.1)
    (preserves : ∀ a ∈ h.1,∀ b ∈ h.1,adjacent h a b = adjacent (pad g) a b) (same : Bool) :
    Phase h (original g i) (r.map (image g i)) same ↔ Phase fragment (0,22) r same := by
  let localGraph := interior fragment (0,22) r
  let hostGraph := interior h (original g i) (r.map (image g i))
  let point := image g i
  have localBound {x : Nat} (used : x ∈ localGraph.1) : x < 23 := by
    rcases interior_member.mp used with h | h | h
    · exact h.symm ▸ (show 0 < 23 by decide)
    · exact h.symm ▸ (show 22 < 23 by decide)
    · exact bounded x h
  have toHost {x : Nat} (used : x ∈ localGraph.1) : point x ∈ hostGraph.1 := by
    rcases interior_member.mp used with h | h | h
    · exact interior_member.mpr (.inl (congrArg point h |>.trans (image_zero g i)))
    · exact interior_member.mpr (.inr (.inl (congrArg point h |>.trans (image_last g i))))
    · exact interior_member.mpr (.inr (.inr (List.mem_map_of_mem h)))
  have fromHost {x : Nat} (used : x ∈ hostGraph.1) : ∃ a ∈ localGraph.1,point a = x := by
    rcases interior_member.mp used with h | h | h
    · exact ⟨0,interior_member.mpr (.inl rfl),(image_zero g i).trans h.symm⟩
    · exact ⟨22,interior_member.mpr (.inr (.inl rfl)),(image_last g i).trans h.symm⟩
    · obtain ⟨a,ha,eq⟩ := List.mem_map.mp h
      exact ⟨a,interior_member.mpr (.inr (.inr ha)),eq⟩
  have preservesLink {a b : Nat} (ha : a ∈ localGraph.1) (hb : b ∈ localGraph.1) :
      adjacent hostGraph (point a) (point b) = adjacent localGraph a b :=
    (induced_adjacent (g := h) (toHost ha) (toHost hb)).trans <|
      (preserves _ (listed (toHost ha)) _ (listed (toHost hb))).trans <|
        (adjacent_image_exact scope loopless hi (localBound ha) (localBound hb)).trans
          (induced_adjacent (g := fragment) ha hb).symm
  constructor
  · rintro ⟨paint,proper,first,last⟩
    have good : Proper localGraph (fun a => paint (point a)) := fun a ha b hb edge =>
      proper _ (toHost ha) _ (toHost hb) ((preservesLink ha hb).trans edge)
    exact ⟨_,good,by simpa only [point,image_zero] using first,
      by simpa only [point,image_last] using last⟩
  · rintro ⟨paint,proper,first,last⟩
    let f (a : Nat) := paint (recover g i a)
    have identical {a : Nat} (ha : a ∈ localGraph.1) : f (point a) = paint a := by
      change paint (recover g i (image g i a)) = paint a
      rw [recover_image scope loopless hi (localBound ha)]
    have good : Proper hostGraph f := by
      intro x hx y hy edge
      obtain ⟨a,ha,rfl⟩ := fromHost hx
      obtain ⟨b,hb,rfl⟩ := fromHost hy
      rw [identical ha,identical hb]
      exact proper a ha b hb ((preservesLink ha hb).symm.trans edge)
    have a := identical (a := 0) (interior_member.mpr (.inl rfl))
    have b := identical (a := 22) (interior_member.mpr (.inr (.inl rfl)))
    exact ⟨f,good,by simpa only [point,image_zero] using a.trans first,
      by simpa only [point,image_last] using b.trans last⟩

def keptLocal (g h : Graph) (i : Nat) : List Nat :=
  let start := offset g i
  ((List.range 21).filter fun j => h.1.contains (start+j)).map (·+1)

theorem kept_local_names (g h : Graph) (i : Nat) :
    (keptLocal g h i).map (image g i) = (names g i).filter h.1.contains := by
  simp only [keptLocal,names,List.filter_map,List.map_map]
  apply List.map_congr_left
  intro j used
  have jSmall := List.mem_range.mp (List.mem_filter.mp used).1
  change image g i (j+1) = offset g i+j
  rw [image_private (by omega) (by omega),Nat.add_sub_cancel]

def localPhaseBits (g h : Graph) (i : Nat) : Bool × Bool :=
  (LargeGirthTilePhases.permitsEqual (keptLocal g h i),true)

theorem local_phase_bits_exact {g h : Graph} {i : Nat} (scope : Scoped g) (loopless : Loopless g)
    (edgeIndex : i < g.2.length) (first : (original g i).1 ∈ h.1) (last : (original g i).2 ∈ h.1)
    (preserves : ∀ a ∈ h.1,∀ b ∈ h.1,adjacent h a b = adjacent (pad g) a b) :
    let r := (names g i).filter h.1.contains
    ((localPhaseBits g h i).1 = true ↔ Phase h (original g i) r true) ∧
      ((localPhaseBits g h i).2 = true ↔ Phase h (original g i) r false) := by
  let retained := keptLocal g h i
  have bounded (x : Nat) (used : x ∈ retained) : x < 23 := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp used
    have jSmall := List.mem_range.mp (List.mem_filter.mp hj).1
    omega
  have listed : (interior h (original g i) (retained.map (image g i))).1 ⊆ h.1 := by
    intro x used
    rcases interior_member.mp used with hA | hB | hC
    · exact hA.symm ▸ first
    · exact hB.symm ▸ last
    · rw [kept_local_names] at hC
      exact List.contains_iff_mem.mp (List.mem_filter.mp hC).2
  have phases (same : Bool) : Phase h (original g i) ((names g i).filter h.1.contains) same ↔
      Phase fragment (0,22) (keptLocal g h i) same := by
    rw [← kept_local_names g h i]
    exact phase_image_exact scope loopless edgeIndex bounded listed preserves same
  exact ⟨(LargeGirthTilePhases.permits_equal_exact _).trans (phases true).symm,
    ⟨fun _ => (phases false).mpr (LargeGirthTilePhases.different_for_every_trace _),fun _ => rfl⟩⟩

end CanonicalResidual.ColourApexFold.LargeGirthPadding
