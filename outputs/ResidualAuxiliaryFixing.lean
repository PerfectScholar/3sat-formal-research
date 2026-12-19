import ResidualWideAuxiliaryMinimum

/-! A variable that cannot be fixed to a given bit has an accepted input forcing the opposite bit. -/
namespace CanonicalResidual.WideAuxiliary

open Cslib.Logic.PL

def FixedExtension (f : CNF Nat) (aux : Finset Nat) (x : Nat) (bit : Bool) (a : Nat → Bool) : Prop :=
  ∃ b : Nat → Bool, (∀ v ∉ aux, b v = a v) ∧ b x = bit ∧ f.eval b = true

theorem restrict_fixed_extension {f : CNF Nat} {aux : Finset Nat} {x : Nat}
    (inside : x ∈ aux) (bit : Bool) (a : Nat → Bool) :
    ExtendsBy (f.restrict x bit) (aux.erase x) a ↔ FixedExtension f aux x bit a := by
  constructor
  · rintro ⟨b,agrees,model⟩
    refine ⟨Function.update b x bit,fun v outside => ?_,by simp,?_⟩
    · have different : v ≠ x := fun same => outside (same.symm ▸ inside)
      have untouched : v ∉ aux.erase x := fun used => outside (Finset.mem_erase.mp used).2
      simpa [Function.update_of_ne different] using agrees v untouched
    · simpa only [CNF.eval_restrict] using model
  · rintro ⟨b,agrees,fixed,model⟩
    let c := Function.update b x (a x)
    refine ⟨c,fun v outside => ?_,?_⟩
    · by_cases same : v = x
      · simp [c,same]
      · have originalOutside : v ∉ aux := fun used => outside (Finset.mem_erase.mpr ⟨same,used⟩)
        simpa [c,Function.update_of_ne same] using agrees v originalOutside
    · rw [CNF.eval_restrict]
      have restored : Function.update c x bit = b := by
        funext v
        by_cases same : v = x
        · simp [same,fixed]
        · simp [c,Function.update_of_ne same]
      rwa [restored]

theorem restrict_represents_iff {f : CNF Nat} {aux : Finset Nat} {x : Nat} {target : Clause Nat}
    (inside : x ∈ aux) (exact : Represents f aux target) (bit : Bool) :
    Represents (f.restrict x bit) (aux.erase x) target ↔
      ∀ a, Clause.eval a target = true → FixedExtension f aux x bit a := by
  constructor
  · intro fits a accepted
    exact (restrict_fixed_extension inside bit a).mp ((fits a).mpr accepted)
  · intro covers a
    rw [restrict_fixed_extension inside]
    exact ⟨fun ⟨b,same,_,model⟩ => (exact a).mp ⟨b,same,model⟩,covers a⟩

theorem failure_to_fix_forces {f : CNF Nat} {aux : Finset Nat} {x : Nat} {target : Clause Nat}
    (inside : x ∈ aux) (exact : Represents f aux target) {bit : Bool}
    (cannotFix : ¬ Represents (f.restrict x (!bit)) (aux.erase x) target) :
    ∃ a, Clause.eval a target = true ∧
      ∀ b, (∀ v ∉ aux, b v = a v) → f.eval b = true → b x = bit := by
  classical
  by_contra none
  apply cannotFix
  apply (restrict_represents_iff inside exact _).mpr
  intro a accepted
  by_contra missing
  apply none
  refine ⟨a,accepted,?_⟩
  intro b same model
  by_contra wrong
  have other : b x = !bit := by cases bit <;> cases h : b x <;> simp_all
  exact missing ⟨b,same,other,model⟩

theorem restrict_preserves_width {f : CNF Nat} {bound : Nat} (width : ∀ r ∈ f, r.length ≤ bound)
    (x : Nat) (bit : Bool) : ∀ r ∈ f.restrict x bit, r.length ≤ bound := by
  intro r used
  obtain ⟨s,kept,rfl⟩ := List.mem_map.mp used
  exact (List.length_filter_le ..).trans (width s (List.mem_filter.mp kept).1)

end CanonicalResidual.WideAuxiliary

#print axioms CanonicalResidual.WideAuxiliary.restrict_represents_iff
#print axioms CanonicalResidual.WideAuxiliary.failure_to_fix_forces
