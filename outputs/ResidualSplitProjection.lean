import ResidualSplitDiscovery
import ResidualPairSpareProjection

/-! Certify the phase discovered by scanning both one-sign groups. -/
namespace CanonicalResidual.SplitSigns

open Finset Cslib.Logic.PL Phase GridBarrier

private theorem mem_phase {v : Nat} {s : Bool} : (v,s) ∈ phase ↔ v ∈ endpoints ∧ s = true := by
  simp [phase,and_comm]

private theorem phase_names : Obligation.names phase = endpoints := by
  ext v
  simp [Obligation.mem_names,mem_phase]

private theorem chosen {a : Nat} (used : a ∈ endpoints) : (a,true) ∈ phase :=
  mem_phase.mpr ⟨used,rfl⟩

private theorem guards_reduce {a r : Nat} (aUsed : a ∈ endpoints) (far : 2 ≤ r) :
    Disjoint (Obligation.guard a r) phase ∧
      (Obligation.guard a r).filter (fun l => l.1 ∉ Obligation.names phase) = Grids.supportRow r := by
  have away (i : Nat) : shift r i ∉ endpoints := by
    intro h
    have limit := end_small _ h
    change 9*r+i < 18 at limit
    omega
  constructor
  · apply Finset.disjoint_left.mpr
    intro l present marked
    simp only [Obligation.guard,Finset.mem_insert,Finset.mem_singleton] at present
    rcases present with rfl | rfl | rfl
    · exact Bool.false_ne_true (mem_phase.mp marked).2
    · exact away 4 (mem_phase.mp marked).1
    · exact away 5 (mem_phase.mp marked).1
  · simp [Obligation.guard,Grids.supportRow,phase_names,Finset.filter_insert,Finset.filter_singleton,aUsed,away]

private theorem split_post {f : Key} {row : Row} :
    row ∈ restrictPlan (split f) phase ↔
      row ∈ restrictPlan (Separator.base f) phase ∨
        ∃ r ∈ Obligation.sourceRoots f, Grids.supportRow r = row := by
  constructor
  · intro used
    obtain ⟨c,hc,disj,rfl⟩ := mem_restrictPlan.mp used
    change c ∈ Separator.base f ∪ (links f ∪ guards f) at hc
    rcases Finset.mem_union.mp hc with base | extra
    · exact Or.inl (mem_restrictPlan.mpr ⟨c,base,disj,rfl⟩)
    rcases Finset.mem_union.mp extra with link | guard
    · obtain ⟨s,i,v,_,_,_,rfl⟩ := mem_links.mp link
      exact (Finset.disjoint_left.mp disj (by simp [busRow]) (chosen (endpoint_left s i))).elim
    · obtain ⟨a,ha,r,root,rfl⟩ := mem_guards.mp guard
      exact Or.inr ⟨r,root,(guards_reduce ha (Obligation.sourceRoots_ge root)).2.symm⟩
  · rintro (base | ⟨r,root,rfl⟩)
    · obtain ⟨c,hc,d,rfl⟩ := mem_restrictPlan.mp base
      exact mem_restrictPlan.mpr ⟨c,Finset.mem_union_left _ hc,d,rfl⟩
    · have used : 0 ∈ endpoints := by decide
      have inside : Obligation.guard 0 r ∈ split f := Finset.mem_union_right _
        (Finset.mem_union_right _ (mem_guards.mpr ⟨0,used,r,root,rfl⟩))
      have result := guards_reduce used (Obligation.sourceRoots_ge root)
      exact mem_restrictPlan.mpr ⟨_,inside,result.1,result.2⟩

private theorem reinforced_post {f : Key} {row : Row} :
    row ∈ restrictPlan (Obligation.reinforced f) phase ↔
      row ∈ restrictPlan (Separator.base f) phase ∨
        ∃ r ∈ Obligation.sourceRoots f, Grids.supportRow r = row := by
  have zero : 0 ∈ endpoints := by decide
  have nine : 9 ∈ endpoints := by decide
  constructor
  · intro used
    obtain ⟨c,hc,disj,rfl⟩ := mem_restrictPlan.mp used
    rcases Finset.mem_union.mp hc with anchored | pressure
    · rcases Finset.mem_union.mp anchored with base | link
      · exact Or.inl (mem_restrictPlan.mpr ⟨c,base,disj,rfl⟩)
      · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp link
        exact (Finset.disjoint_left.mp disj (by simp [Separator.link]) (chosen zero)).elim
    rcases Finset.mem_union.mp pressure with link | guards
    · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp link
      exact (Finset.disjoint_left.mp disj (by simp [Obligation.negativeLink]) (chosen zero)).elim
    · obtain ⟨r,root,guard⟩ := Finset.mem_biUnion.mp guards
      have far := Obligation.sourceRoots_ge root
      rcases Finset.mem_insert.mp guard with rfl | last
      · exact Or.inr ⟨r,root,(guards_reduce zero far).2.symm⟩
      · obtain rfl := Finset.mem_singleton.mp last
        exact Or.inr ⟨r,root,(guards_reduce nine far).2.symm⟩
  · rintro (base | ⟨r,root,rfl⟩)
    · obtain ⟨c,hc,d,rfl⟩ := mem_restrictPlan.mp base
      exact mem_restrictPlan.mpr ⟨c,Finset.mem_union_left _ (Finset.mem_union_left _ hc),d,rfl⟩
    · have inside : Obligation.guard 0 r ∈ Obligation.reinforced f := Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r,root,Finset.mem_insert_self _ _⟩))
      have result := guards_reduce zero (Obligation.sourceRoots_ge root)
      exact mem_restrictPlan.mpr ⟨_,inside,result.1,result.2⟩

private def extra : Row := {(2,true),(3,true),(4,true),(7,true),(8,true),
  (11,true),(12,true),(13,true),(16,true),(17,true)}

theorem restrict_phase_eq_reinforced (f : Key) :
    restrictPlan (split f) phase = restrictPlan (Obligation.reinforced f) phase := by
  ext row
  rw [split_post,reinforced_post]

theorem candidate_subset_source (f : Key) :
    candidate 8 (split f) phase ⊆ Grids.sourceRows f := by
  have composite : phase = Grids.chooseAnchors ∪ extra := by decide
  have apart : Disjoint (Obligation.names Grids.chooseAnchors) (Obligation.names extra) := by decide
  have small : ∀ v ∈ Obligation.names extra, v < 18 := by decide
  unfold candidate
  rw [restrict_phase_eq_reinforced,composite,← Paired.restrict_twice _ _ _ apart]
  exact Paired.compact_anchored_rows f extra small (by unfold Holds; decide) (by unfold Holds; decide)

theorem offer_split (f : Key) :
    SignedPlan.offer 8 (split f) = some (candidate 8 (split f) phase) := by
  have covers : Covers (candidate 8 (split f) phase) (split f) := by
    intro row hr
    exact ⟨row,source_included f (candidate_subset_source f hr),Finset.Subset.refl _⟩
  have active : 0 ∈ vars (split f) := by
    rw [same_names]
    exact Separator.range_in_base f (by decide)
  have used : vars (candidate 8 (split f) phase) ⊆ (vars (split f)).erase 0 := by
    intro v hv
    have live := Separator.vars_mono (Separator.compact_subset 8 (restrictPlan (split f) phase)) hv
    obtain ⟨old,away⟩ := Finset.mem_sdiff.mp (vars_restrictPlan _ _ live)
    exact Finset.mem_erase.mpr ⟨fun eq => away (eq.symm ▸ (by decide : 0 ∈ Obligation.names phase)),old⟩
  have desc := (Finset.card_le_card used).trans_lt (Finset.card_erase_lt_of_mem active)
  have consistent : ¬ Tautological phase := by decide
  have nonempty : phase.Nonempty := by decide
  simp [SignedPlan.offer,plan_split,nonempty,check,consistent,covers,desc]

end CanonicalResidual.SplitSigns

#print axioms CanonicalResidual.SplitSigns.candidate_subset_source
#print axioms CanonicalResidual.SplitSigns.offer_split
