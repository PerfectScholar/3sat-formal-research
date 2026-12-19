import AffineConditionalWitnessesLower

/-! Exact late-guard queries are equivalent to hitting one-more-equation fibres. -/
namespace BooleanWitnessAlgebra.Conditional

open AffinePivotDefect

variable {I : Type} [DecidableEq I]

def ReusableOn (k : Nat) (bank target : Set (Finset I)) : Prop :=
  ∀ guards : List (Form I), guards.length ≤ k → ∀ q : Form I,
    LawOn bank guards q ↔ LawOn target guards q

def Hits (r : Nat) (bank target : Set (Finset I)) : Prop :=
  ∀ guards : List (Form I), guards.length ≤ r →
    (∃ s ∈ target, On guards (bitVector s)) → ∃ s ∈ bank, On guards (bitVector s)

private def complement (q : Form I) : Form I := AffineMap.const F₂ _ 1 - q

omit [DecidableEq I] in
private theorem complement_eq (q : Form I) (a : Point I) :
    complement q a = 0 ↔ q a = 1 := by
  change (1 : F₂) - q a = 0 ↔ q a = 1
  rw [sub_eq_zero,eq_comm]

theorem reusable_iff_hits {k : Nat} {bank target : Set (Finset I)} (sub : bank ⊆ target) :
    ReusableOn k bank target ↔ Hits (k+1) bank target := by
  constructor
  · intro ready tests bound hasPoint
    cases tests with
    | nil =>
      obtain ⟨s,source,_⟩ := hasPoint
      by_contra no
      let q : Form I := AffineMap.const F₂ _ 1
      have checked : LawOn bank [] q := fun a h valid => (no ⟨a,h,valid⟩).elim
      have all := (ready [] (by simp) q).mp checked
      exact one_ne_zero (all s source (by simp [On]))
    | cons head tail =>
      have small : tail.length ≤ k := by simpa using bound
      obtain ⟨s,source,valid⟩ := hasPoint
      have validHead := valid head List.mem_cons_self
      have validTail : On tail (bitVector s) := fun f used => valid f (List.mem_cons_of_mem _ used)
      by_contra no
      have checked : LawOn bank tail (complement head) := by
        intro a used holds
        apply (complement_eq ..).mpr
        rcases bit_cases (head (bitVector a)) with zero | one
        · apply False.elim
          apply no
          refine ⟨a,used,fun f hf => ?_⟩
          rcases List.mem_cons.mp hf with rfl | more
          · exact zero
          · exact holds f more
        · exact one
      have contradictionAt := (complement_eq ..).mp
        ((ready tail small (complement head)).mp checked s source validTail)
      exact zero_ne_one (validHead.symm.trans contradictionAt)
  · intro hits guards small q
    refine ⟨?_,fun all s used => all s (sub used)⟩
    intro checked s source before
    rcases bit_cases (q (bitVector s)) with zero | one
    · exact zero
    · exfalso
      have hasPoint : ∃ a ∈ target, On (complement q :: guards) (bitVector a) := by
        refine ⟨s,source,fun f hf => ?_⟩
        rcases List.mem_cons.mp hf with rfl | rest
        · exact (complement_eq ..).mpr one
        · exact before f rest
      obtain ⟨a,used,locked⟩ := hits _ (by simpa using small) hasPoint
      have accepted := checked a used (fun f hf => locked f (List.mem_cons_of_mem _ hf))
      have denied := (complement_eq ..).mp (locked _ List.mem_cons_self)
      exact zero_ne_one (accepted.symm.trans denied)

theorem reusable_univ_iff_hits {k : Nat} (bank : Finset (Finset I)) :
    Reusable k bank ↔ Hits (k+1) (bank : Set (Finset I)) Set.univ :=
  reusable_iff_hits (Set.subset_univ _)

end BooleanWitnessAlgebra.Conditional
