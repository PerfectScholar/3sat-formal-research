import ResidualComponents

/-! A small set of bridge variables does not prevent global coverage tests
from counting almost the entire opposite side as uncovered. -/
namespace CanonicalResidual.CoverageMask

open Finset Cslib.Logic.PL Phase

def Scoped (f : Key) (left right bridge : Finset Nat) : Prop :=
  ∀ row ∈ f, Obligation.names row ⊆ left ∨
    Obligation.names row ⊆ right ∨ Obligation.names row ⊆ bridge

private theorem missing_across (f : Key) (p : Nat × Nat) (left right bridge : Finset Nat)
    (separate : Disjoint left right) (covered : Scoped f left right bridge)
    (inside : p.1 ∈ left) :
    ((vars f ∩ right) \ (insert p.1 (insert p.2 bridge))) ⊆ TailCoverage.missing f p := by
  intro v used
  obtain ⟨side,unused⟩ := Finset.mem_sdiff.mp used
  obtain ⟨live,hv⟩ := Finset.mem_inter.mp side
  have va : v ≠ p.1 := fun eq => unused (Finset.mem_insert.mpr (Or.inl eq))
  have vb : v ≠ p.2 := fun eq => unused (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl eq))))
  have noRow (s : Bool) : busRow p.1 p.2 v s ∉ f := by
    intro row
    have aNamed : p.1 ∈ Obligation.names (busRow p.1 p.2 v s) :=
      Obligation.mem_names.mpr ⟨true,by simp [busRow]⟩
    have vNamed : v ∈ Obligation.names (busRow p.1 p.2 v s) :=
      Obligation.mem_names.mpr ⟨s,by simp [busRow]⟩
    rcases covered _ row with l | r | b
    · exact Finset.disjoint_left.mp separate (l vNamed) hv
    · exact Finset.disjoint_left.mp separate inside (r aNamed)
    · exact unused (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (b vNamed)))
  exact Finset.mem_filter.mpr ⟨live,va,vb,noRow true,noRow false⟩

private theorem missing_bound (f : Key) (p : Nat × Nat) (left right bridge : Finset Nat)
    (separate : Disjoint left right) (covered : Scoped f left right bridge)
    (inside : p.1 ∈ left) :
    (vars f ∩ right).card ≤ (TailCoverage.missing f p).card + bridge.card + 2 := by
  let exceptions := insert p.1 (insert p.2 bridge)
  let side := vars f ∩ right
  have covers : side ⊆ (side \ exceptions) ∪ exceptions := by
    intro v used
    by_cases mark : v ∈ exceptions
    · exact Finset.mem_union_right _ mark
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨used,mark⟩)
  have remain : (side \ exceptions).card ≤ (TailCoverage.missing f p).card :=
    Finset.card_le_card (missing_across f p left right bridge separate covered inside)
  have small : exceptions.card ≤ bridge.card+2 := by
    unfold exceptions
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
  have upper := (Finset.card_le_card covers).trans (Finset.card_union_le _ _)
  change side.card ≤ _
  omega

theorem deficits (f : Key) (p : Nat × Nat) (left right bridge : Finset Nat)
    (separate : Disjoint left right) (covered : Scoped f left right bridge)
    (cover : vars f ⊆ left ∪ right) (live : p.1 ∈ vars f)
    (largeL : TailCoverage.cap f + bridge.card + 2 < (vars f ∩ left).card)
    (largeR : TailCoverage.cap f + bridge.card + 2 < (vars f ∩ right).card) :
    TailCoverage.cap f < (TailCoverage.missing f p).card := by
  rcases Finset.mem_union.mp (cover live) with inL | inR
  · have bound := missing_bound f p left right bridge separate covered inL
    omega
  · have swapped : Scoped f right left bridge := by
      intro row hr
      rcases covered row hr with l | r | b
      · exact Or.inr (Or.inl l)
      · exact Or.inl r
      · exact Or.inr (Or.inr b)
    have bound := missing_bound f p right left bridge separate.symm swapped inR
    omega

theorem skip (f : Key) (p : Nat × Nat) (left right bridge : Finset Nat)
    (separate : Disjoint left right) (covered : Scoped f left right bridge)
    (cover : vars f ⊆ left ∪ right) (live : p.1 ∈ vars f)
    (largeL : TailCoverage.cap f + bridge.card + 2 < (vars f ∩ left).card)
    (largeR : TailCoverage.cap f + bridge.card + 2 < (vars f ∩ right).card) :
    TailCoverage.query (TailCoverage.cap f) f p = none := by
  have tooMany := deficits f p left right bridge separate covered cover live largeL largeR
  simp [TailCoverage.query,not_le_of_gt tooMany]

theorem no_signed (f : Key) (left right bridge : Finset Nat)
    (separate : Disjoint left right) (covered : Scoped f left right bridge)
    (cover : vars f ⊆ left ∪ right)
    (largeL : TailCoverage.cap f + bridge.card + 2 < (vars f ∩ left).card)
    (largeR : TailCoverage.cap f + bridge.card + 2 < (vars f ∩ right).card)
    (s : Bool) : SignedPlan.edges f s = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p found
  have wire := (SignedPlan.edge_spec.mp found).2
  have deficit := deficits f p left right bridge separate covered cover wire.2.1 largeL largeR
  obtain ⟨v,missing⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt deficit)
  obtain ⟨live,va,vb,pos,neg⟩ := Finset.mem_filter.mp missing
  cases s
  · exact neg (wire.2.2.2 v live va vb)
  · exact pos (wire.2.2.2 v live va vb)

end CanonicalResidual.CoverageMask

#print axioms CanonicalResidual.CoverageMask.skip
#print axioms CanonicalResidual.CoverageMask.no_signed
