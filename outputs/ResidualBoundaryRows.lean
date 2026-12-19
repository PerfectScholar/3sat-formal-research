import ResidualBatchSeparators

/-! The empty-row test detects exactly the clauses contained in a conditioned boundary. -/
namespace CanonicalResidual.BatchSeparators

def boundaryRows (f : Key) (boundary : Finset Nat) : Key :=
  f.filter fun row => ∀ l ∈ row, l.1 ∈ boundary

theorem mem_plan_iff {boundary bits : Finset Nat} {l : Nat × Bool} :
    l ∈ plan boundary bits ↔ l.1 ∈ boundary ∧ decide (l.1 ∈ bits) = l.2 := by
  constructor
  · intro present
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp present
    exact ⟨hv,rfl⟩
  · rintro ⟨inside,matchBit⟩
    exact Finset.mem_image.mpr ⟨l.1,inside,Prod.ext rfl matchBit⟩

theorem no_empty_residual_iff (f : Key) (boundary bits : Finset Nat) :
    (∅ : Row) ∉ residual f boundary bits ↔
      Holds (fun v => decide (v ∈ bits)) (boundaryRows f boundary) := by
  constructor
  · intro noEmpty row hr
    obtain ⟨original,inside⟩ := Finset.mem_filter.mp hr
    by_contra noHit
    have separate : Disjoint row (plan boundary bits) := Finset.disjoint_left.mpr fun l used fixed =>
      noHit ⟨l,used,(mem_plan_iff.mp fixed).2⟩
    apply noEmpty
    refine Phase.mem_restrictPlan.mpr ⟨row,original,separate,?_⟩
    rw [names_plan]
    exact Finset.filter_false_of_mem (fun l hl deny => deny (inside l hl))
  · intro legal empty
    obtain ⟨row,original,separate,erased⟩ := Phase.mem_restrictPlan.mp empty
    rw [names_plan] at erased
    have inside (l : Nat × Bool) (hl : l ∈ row) : l.1 ∈ boundary := by
      by_contra off
      have stays : l ∈ row.filter (fun l => l.1 ∉ boundary) := Finset.mem_filter.mpr ⟨hl,off⟩
      exact Finset.notMem_empty l (erased ▸ stays)
    obtain ⟨l,used,hit⟩ := legal row (Finset.mem_filter.mpr ⟨original,inside⟩)
    exact Finset.disjoint_left.mp separate used (mem_plan_iff.mpr ⟨inside l used,hit⟩)

end CanonicalResidual.BatchSeparators

#print axioms CanonicalResidual.BatchSeparators.no_empty_residual_iff
