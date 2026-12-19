import ResidualSeparatorSearch

/-! Erase the union of locally neutral interiors found on one snapshot. -/
namespace CanonicalResidual.Separator

open Finset

/-- Any boundary assignment admits a repair that satisfies the touched rows. -/
def Neutral (f : Key) (inside : Finset Nat) : Prop :=
  ∀ a : Nat → Bool, ∃ b : Nat → Bool,
    (∀ v ∉ inside, b v = a v) ∧ Holds b (touched f inside)

theorem neutral_empty (f : Key) : Neutral f ∅ := by
  intro a
  refine ⟨a,fun _ _ => rfl,?_⟩
  intro r present
  obtain ⟨_,v,_,bad⟩ := mem_touched.mp present
  simp at bad

theorem neutral_cut {cap : Nat} {f : Key} {fence inside : Finset Nat}
    (pass : cutCheck cap f fence inside = true) : Neutral f inside := by
  have once : touched (touched f inside) inside = touched f inside := by
    ext r
    constructor
    · exact fun h => (mem_touched.mp h).1
    · intro h
      obtain ⟨_,v,hv,used⟩ := mem_touched.mp h
      exact mem_touched.mpr ⟨h,v,hv,used⟩
  obtain ⟨_,_,disjoint,_,boundary,compatible⟩ := cutCheck_iff.mp pass
  intro a
  have outsideTrue : Holds a (outside (touched f inside) inside) := by
    intro r hr
    have bad : r ∈ touched f inside \ touched f inside := by simpa only [outside,once] using hr
    exact ((Finset.mem_sdiff.mp bad).2 (Finset.mem_sdiff.mp bad).1).elim
  exact lift_outside disjoint (by simpa only [IsBoundary,once] using boundary)
    (by simpa only [Compatible,once] using compatible) outsideTrue

theorem neutral_union {f : Key} {left right : Finset Nat}
    (aSafe : Neutral f left) (bSafe : Neutral f right) : Neutral f (left ∪ right) := by
  intro a
  obtain ⟨b,agreesB,solvesB⟩ := bSafe a
  obtain ⟨c,agreesC,solvesC⟩ := aSafe b
  refine ⟨c,fun v out => (agreesC v (fun seen => out (Finset.mem_union_left _ seen))).trans
    (agreesB v (fun seen => out (Finset.mem_union_right _ seen))),?_⟩
  intro row present
  obtain ⟨original,l,inRow,inSome⟩ := mem_touched.mp present
  by_cases seen : row ∈ touched f left
  · exact solvesC row seen
  · have inRight : l.1 ∈ right :=
      (Finset.mem_union.mp inSome).resolve_left (fun h => seen (mem_touched.mpr ⟨original,l,inRow,h⟩))
    obtain ⟨w,hw,sat⟩ := solvesB row (mem_touched.mpr ⟨original,l,inRow,inRight⟩)
    exact ⟨w,hw,(agreesC w.1 (fun h => seen (mem_touched.mpr ⟨original,w,hw,h⟩))).trans sat⟩

theorem neutral_erase {f : Key} {inside : Finset Nat} (cert : Neutral f inside) :
    Sat (outside f inside) ↔ Sat f := by
  constructor
  · rintro ⟨a,good⟩
    obtain ⟨b,agrees,hits⟩ := cert a
    refine ⟨b,?_⟩
    intro row hr
    by_cases seen : row ∈ touched f inside
    · exact hits row seen
    · obtain ⟨l,hl,sat⟩ := good row (Finset.mem_sdiff.mpr ⟨hr,seen⟩)
      exact ⟨l,hl,(agrees l.1 (fun h => seen (mem_touched.mpr ⟨hr,l,hl,h⟩))).trans sat⟩
  · rintro ⟨a,good⟩
    exact ⟨a,fun r hr => good r (Finset.mem_sdiff.mp hr).1⟩

def accepted (cap : Nat) (f : Key) : Finset (Finset Nat × Finset Nat) :=
  ((cutCandidates f).filter fun p => cutCheck cap f p.1 p.2).toFinset

def interiors (cap : Nat) (f : Key) : Finset Nat := (accepted cap f).biUnion Prod.snd

private theorem neutral_biUnion {ι : Type} (f : Key) (S : Finset ι) (sites : ι → Finset Nat)
    (safe : ∀ p ∈ S, Neutral f (sites p)) : Neutral f (S.biUnion sites) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using neutral_empty f
  | @insert v rest fresh ih =>
    rw [Finset.biUnion_insert]
    exact neutral_union (safe v (Finset.mem_insert_self _ _)) (ih (fun p hp => safe p (Finset.mem_insert_of_mem hp)))

def compact (cap : Nat) (f : Key) : Key := outside f (interiors cap f)

theorem compact_sat (cap : Nat) (f : Key) : Sat (compact cap f) ↔ Sat f := by
  apply neutral_erase (neutral_biUnion f _ _ ?_)
  intro p present
  exact neutral_cut (List.mem_filter.mp (List.mem_toFinset.mp present)).2

theorem compact_subset (cap : Nat) (f : Key) : compact cap f ⊆ f :=
  Finset.sdiff_subset

theorem compact_no_cuts {cap : Nat} {f : Key}
    (none : ∀ fence inside : Finset Nat, fence.card ≤ 1 → cutCheck cap f fence inside = false) :
    compact cap f = f := by
  have empty : accepted cap f = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p present
    obtain ⟨inList,check⟩ := List.mem_filter.mp (List.mem_toFinset.mp present)
    rw [none p.1 p.2 (cutCandidates_fence inList)] at check
    contradiction
  simp [compact, outside, interiors, empty, touched]

theorem valid_cut_included {cap : Nat} {f : Key} {fence inside : Finset Nat}
    (fenceActive : fence ⊆ vars f) (fenceSmall : fence.card ≤ 1)
    (checked : cutCheck cap f fence inside = true) : inside ⊆ interiors cap f := by
  intro seed hseed
  obtain ⟨_,insideActive,disjoint,limit,closed,compatible⟩ := cutCheck_iff.mp checked
  have seedAllowed : seed ∈ vars f \ fence := Finset.mem_sdiff.mpr
    ⟨insideActive hseed, fun h => Finset.disjoint_left.mp disjoint hseed h⟩
  let c := component f fence seed
  have less : c ⊆ inside := component_least closed hseed
  have cClosed : IsBoundary f fence c := component_closed seedAllowed
  have good : cutCheck cap f fence c = true := cutCheck_iff.mpr
    ⟨⟨seed,component_seed f fence seed⟩, less.trans insideActive,
      Finset.disjoint_of_subset_left less disjoint, (Finset.card_le_card less).trans limit,
      cClosed, compatible_of_closed_subset less disjoint cClosed compatible⟩
  have listed : (fence,c) ∈ cutCandidates f := by
    unfold cutCandidates
    apply List.mem_flatMap.mpr
    refine ⟨fence, ?_, List.mem_map.mpr ⟨seed, (Finset.mem_sort _).mpr (insideActive hseed), rfl⟩⟩
    by_cases empty : fence.card = 0
    · obtain rfl := Finset.card_eq_zero.mp empty
      exact List.mem_cons_self
    · have one : fence.card = 1 := by omega
      obtain ⟨name, rfl⟩ := Finset.card_eq_one.mp one
      exact List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨name, (Finset.mem_sort _).mpr (fenceActive (Finset.mem_singleton_self _)), rfl⟩)
  exact Finset.mem_biUnion.mpr ⟨(fence,c),List.mem_toFinset.mpr
    (List.mem_filter.mpr ⟨listed,good⟩),component_seed f fence seed⟩

end CanonicalResidual.Separator

#print axioms CanonicalResidual.Separator.neutral_union
#print axioms CanonicalResidual.Separator.compact_sat
#print axioms CanonicalResidual.Separator.valid_cut_included
