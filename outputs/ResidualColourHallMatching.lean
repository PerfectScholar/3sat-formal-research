import ResidualColourHallPeel
import Mathlib.Combinatorics.Hall.Basic

namespace CanonicalResidual.ColourApexFold.ColourDomain.HallPeel

abbrev Menu (q : State) (v : Nat) := {c : Nat // c ∈ colours q.2 v}

def Covers (q : State) (v : Nat) : Prop :=
  ∃ pick : Menu q v → Nat,Function.Injective pick ∧
    ∀ c,pick c ∈ neighbourhood q.1 v ∧ (pick c,c.val) ∈ q.2

theorem submenu_complete {s : Finset Nat} (range : ∀ c ∈ s,c < 3) :
    ∃ cs ∈ submenus,cs.toFinset = s := by
  let cs := palette.filter fun c => decide (c ∈ s)
  have listed : cs ∈ submenus := by
    by_cases h₀ : 0 ∈ s <;> by_cases h₁ : 1 ∈ s <;> by_cases h₂ : 2 ∈ s <;>
      simp [cs,palette,submenus,h₀,h₁,h₂]
  refine ⟨cs,listed,Finset.ext fun c => ?_⟩
  rw [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun used => ⟨?_,used⟩⟩
  have bound := range c used
  interval_cases c <;> decide

private theorem allowed_in_palette {q : State} {v c : Nat} (used : c ∈ colours q.2 v) :
    c < 3 := by
  have color := (List.mem_filter.mp used).1
  simp only [palette,List.mem_cons,List.not_mem_nil,or_false] at color
  rcases color with rfl | rfl | rfl <;> decide

theorem covers_blocks_erasure {q : State} {v : Nat} (cover : Covers q v) :
    removable q v = false := by
  apply Bool.eq_false_iff.mpr
  intro erase
  obtain ⟨_,cs,listed,allowed,short⟩ := removable_exact.mp erase
  obtain ⟨pick,unique,valid⟩ := cover
  let embed (i : cs.toFinset) : Menu q v :=
    ⟨i.val,(mem_colours (submenu_range listed (List.mem_toFinset.mp i.property))).mpr
      (allowed i.val (List.mem_toFinset.mp i.property))⟩
  let into (i : cs.toFinset) : (offers (q.2,neighbourhood q.1 v) cs).toFinset :=
    ⟨pick (embed i),List.mem_toFinset.mpr (mem_offers.mpr
      ⟨(valid (embed i)).1,i.val,List.mem_toFinset.mp i.property,(valid (embed i)).2⟩)⟩
  have inject : Function.Injective into := by
    intro a b same
    have images : pick (embed a) = pick (embed b) := congrArg Subtype.val same
    exact Subtype.ext (congrArg (fun c : Menu q v => c.val) (unique images))
  have enough := Finset.card_le_card_of_injective inject
  rw [List.toFinset_card_of_nodup (submenu_nodup listed),
    List.toFinset_card_of_nodup (offers_nodup q v cs)] at enough
  exact (Nat.not_lt_of_ge enough) short

theorem nonremovable_has_cover {q : State} {v : Nat} (noLoop : adjacent q.1 v v = false)
    (stays : removable q v = false) : Covers q v := by
  let family (c : Menu q v) := (offers (q.2,neighbourhood q.1 v) [c.val]).toFinset
  have enough (indices : Finset (Menu q v)) : indices.card ≤ (indices.biUnion family).card := by
    let labels := indices.image Subtype.val
    have natural (c : Nat) (used : c ∈ labels) : c < 3 := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp used
      exact allowed_in_palette i.property
    obtain ⟨cs,listed,shape⟩ := submenu_complete natural
    have allowed (c : Nat) (used : c ∈ cs) : (v,c) ∈ q.2 := by
      have registered : c ∈ labels := shape ▸ List.mem_toFinset.mpr used
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp registered
      exact (mem_colours (allowed_in_palette i.property)).mp i.property
    have larger : cs.length ≤ (offers (q.2,neighbourhood q.1 v) cs).length := by
      by_contra short
      have yes : removable q v = true :=
        removable_exact.mpr ⟨noLoop,cs,listed,allowed,Nat.lt_of_not_ge short⟩
      rw [stays] at yes
      contradiction
    have names : indices.card = cs.length := by
      rw [← List.toFinset_card_of_nodup (submenu_nodup listed),shape]
      exact (Finset.card_image_of_injective indices Subtype.val_injective).symm
    have union : indices.biUnion family = (offers (q.2,neighbourhood q.1 v) cs).toFinset := by
      ext u
      rw [Finset.mem_biUnion,List.mem_toFinset,mem_offers]
      constructor
      · rintro ⟨i,hi,accepted⟩
        have h := mem_offers.mp (List.mem_toFinset.mp accepted)
        obtain ⟨c,cHere,colour⟩ := h.2
        have label : i.val ∈ labels := Finset.mem_image.mpr ⟨i,hi,rfl⟩
        exact ⟨h.1,c,(List.mem_singleton.mp cHere).symm ▸ List.mem_toFinset.mp (shape.symm ▸ label),colour⟩
      · rintro ⟨live,c,here,colour⟩
        have label : c ∈ labels := shape ▸ List.mem_toFinset.mpr here
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp label
        exact ⟨i,hi,List.mem_toFinset.mpr (mem_offers.mpr ⟨live,i.val,by simp,colour⟩)⟩
    rw [names,union,List.toFinset_card_of_nodup (offers_nodup q v cs)]
    exact larger
  obtain ⟨pick,unique,valid⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective family).mp enough
  refine ⟨pick,unique,fun c => ?_⟩
  have placed := mem_offers.mp (List.mem_toFinset.mp (valid c))
  obtain ⟨value,exactly,allows⟩ := placed.2
  exact ⟨placed.1,(List.mem_singleton.mp exactly) ▸ allows⟩

theorem removable_iff_no_matching {q : State} {v : Nat} (noLoop : adjacent q.1 v v = false) :
    removable q v = true ↔ ¬ Covers q v := by
  constructor
  · intro erase cover
    exact Bool.false_ne_true ((covers_blocks_erasure cover).symm.trans erase)
  · intro noMatch
    cases stays : removable q v
    · exact (noMatch (nonremovable_has_cover noLoop stays)).elim
    · rfl

end CanonicalResidual.ColourApexFold.ColourDomain.HallPeel
