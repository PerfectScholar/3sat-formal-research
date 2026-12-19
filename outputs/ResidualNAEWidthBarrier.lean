import ResidualNAECharged
import ResidualNAEBinaryBarrier

/-! A linear triple intersection forces a width-four resolvent that survives subsumption. -/
namespace CanonicalResidual.NAE

open Cslib.Logic.PL

private theorem side_signed {edges : Hypergraph} {v : Nat} {b : Bool} {r : Row} :
    r ∈ side (signedKey edges) v b ↔ ∃ e ∈ edges, v ∈ e ∧ r = signedRow (e.erase v) b := by
  rw [mem_side]
  constructor
  · rintro ⟨q,used,hit,_,eq⟩
    obtain ⟨e,he,s,rfl⟩ := mem_signedKey.mp used
    obtain ⟨on,rfl⟩ := mem_signedRow.mp hit
    exact ⟨e,he,on,eq.symm.trans (signedRow_erase _ _ _)⟩
  · rintro ⟨e,he,on,rfl⟩
    refine ⟨signedRow e b,mem_signedKey.mpr ⟨e,he,b,rfl⟩,mem_signedRow.mpr ⟨on,rfl⟩,?_,signedRow_erase _ _ _⟩
    intro bad
    have impossible := (mem_signedRow.mp bad).2
    cases b <;> contradiction

private theorem opposite_row_card (e h : Finset Nat) :
    (signedRow e true ∪ signedRow h false).card = e.card + h.card := by
  have apart : Disjoint (signedRow e true) (signedRow h false) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨w,s⟩ left right
    have one := (mem_signedRow.mp left).2
    have other := (mem_signedRow.mp right).2
    cases s <;> contradiction
  rw [Finset.card_union_of_disjoint apart,card_signedRow,card_signedRow]

private theorem resolvents_width_four {edges : Hypergraph} (size : ThreeUniform edges)
    {v : Nat} {r : Row} (used : r ∈ resolvents (signedKey edges) v) : r.card = 4 := by
  obtain ⟨⟨p,hp,q,hq,rfl⟩,_⟩ := mem_resolvents.mp used
  obtain ⟨e,he,on,rfl⟩ := side_signed.mp hp
  obtain ⟨h,hh,also,rfl⟩ := side_signed.mp hq
  rw [opposite_row_card,Finset.card_erase_of_mem on,Finset.card_erase_of_mem also,size e he,size h hh]

theorem refuses_resolution_at_pair {edges : Hypergraph} (size : ThreeUniform edges)
    {v : Nat} {e h : Finset Nat} (he : e ∈ edges) (hh : h ∈ edges)
    (on : v ∈ e) (also : v ∈ h) (intersection : e ∩ h ⊆ {v}) :
    ¬ Admissible (signedKey edges) v := by
  let r := signedRow (e.erase v) true ∪ signedRow (h.erase v) false
  have positive (x : Nat) : (x,true) ∈ r ↔ x ∈ e.erase v := by simp [r,mem_signedRow]
  have negative (x : Nat) : (x,false) ∈ r ↔ x ∈ h.erase v := by simp [r,mem_signedRow]
  have disjoint : Disjoint (e.erase v) (h.erase v) := by
    apply Finset.disjoint_left.mpr
    intro x eUsed hUsed
    have eq := Finset.mem_singleton.mp (intersection (Finset.mem_inter.mpr
      ⟨(Finset.mem_erase.mp eUsed).2,(Finset.mem_erase.mp hUsed).2⟩))
    exact (Finset.mem_erase.mp eUsed).1 eq
  have tautFree : ¬ Tautological r := by
    rintro ⟨⟨x,b⟩,hit,other⟩
    cases b
    · exact Finset.disjoint_left.mp disjoint ((positive x).mp other) ((negative x).mp hit)
    · exact Finset.disjoint_left.mp disjoint ((positive x).mp hit) ((negative x).mp other)
  have emitted : r ∈ resolvents (signedKey edges) v :=
    mem_resolvents.mpr ⟨⟨_,side_signed.mpr ⟨e,he,on,rfl⟩,_,side_signed.mpr ⟨h,hh,also,rfl⟩,rfl⟩,tautFree⟩
  have four := resolvents_width_four size emitted
  have kept : r ∈ eliminate (signedKey edges) v := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_union_right _ emitted,?_⟩
    rintro ⟨candidate,listed,proper⟩
    rcases Finset.mem_union.mp listed with unchanged | generated
    · obtain ⟨source,hs,b,rfl⟩ := mem_signedKey.mp (Finset.mem_filter.mp unchanged).1
      have small : source.card ≤ 2 := by
        cases b
        · have sub : source ⊆ h.erase v := fun w used =>
            (negative w).mp (proper.subset (mem_signedRow.mpr ⟨used,rfl⟩))
          apply (Finset.card_le_card sub).trans
          rw [Finset.card_erase_of_mem also,size h hh]
        · have sub : source ⊆ e.erase v := fun w used =>
            (positive w).mp (proper.subset (mem_signedRow.mpr ⟨used,rfl⟩))
          apply (Finset.card_le_card sub).trans
          rw [Finset.card_erase_of_mem on,size e he]
      rw [size source hs] at small
      omega
    · have smaller := Finset.card_lt_card proper
      rw [resolvents_width_four size generated,four] at smaller
      exact (Nat.lt_irrefl _ smaller)
  intro allowed
  have narrow := allowed.2 r kept
  rw [four] at narrow
  omega

theorem eliminate_refuses_minimal {edges : Hypergraph} (size : ThreeUniform edges)
    (expand : LargeUnions edges 2) (bad : ¬ ∃ a, Coloring edges a)
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a) :
    pickEliminate (signedKey edges) = none := by
  apply pickEliminate_none
  intro v live
  rw [← colourKey_eq_signedKey,vars_colourKey] at live
  obtain ⟨e,he,on⟩ := Finset.mem_biUnion.mp live
  change v ∈ e at on
  let touching := edges.filter fun q => v ∈ q
  have positive := Finset.card_pos.mpr (show touching.Nonempty from ⟨e,Finset.mem_filter.mpr ⟨he,on⟩⟩)
  have notOne := no_leaf_of_minimal_noncolorable edges size bad minimal he on
  obtain ⟨a,ha,b,hb,distinct⟩ := Finset.one_lt_card.mp (show 1 < touching.card from by
    change touching.card ≠ 1 at notOne
    omega)
  obtain ⟨aIn,aV⟩ := Finset.mem_filter.mp ha
  obtain ⟨bIn,bV⟩ := Finset.mem_filter.mp hb
  have small := overlap_small size expand aIn bIn distinct
  have one : ({v} : Finset Nat) = a ∩ b :=
    Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨aV,bV⟩)) (by simpa using small)
  exact refuses_resolution_at_pair size aIn bIn aV bV one.ge

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.refuses_resolution_at_pair
#print axioms CanonicalResidual.NAE.eliminate_refuses_minimal
