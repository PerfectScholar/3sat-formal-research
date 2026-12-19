import PolarityProjection

/-! Optimality of the interface when only signed occurrence sets are given. -/

namespace PolarityProjection

open Finset

variable {I : Type} [DecidableEq I]

private theorem false_with_atoms (A : Finset (I × Bool)) :
    ∃ f : NNF I, f.atoms = A ∧ ∀ x, f.eval x = false := by
  induction A using Finset.induction_on with
  | empty => exact ⟨.const false, rfl, fun _ => rfl⟩
  | @insert lit rest _ ih =>
    obtain ⟨v, p⟩ := lit
    obtain ⟨f, fields, impossible⟩ := ih
    refine ⟨.and (.lit v p) f, ?_, ?_⟩
    · simp [NNF.atoms, fields]
    · intro x
      simp [NNF.eval, impossible]

private theorem literal_with_atoms (A : Finset (I × Bool)) (v : I) (p : Bool)
    (included : (v, p) ∈ A) :
    ∃ f : NNF I, f.atoms = A ∧ ∀ x, f.eval x = (x v == p) := by
  obtain ⟨padding, fields, impossible⟩ := false_with_atoms A
  refine ⟨.or (.lit v p) padding, ?_, ?_⟩
  · simp [NNF.atoms, fields, insert_eq_of_mem included]
  · intro x
    simp [NNF.eval, impossible]

def UniformJoin (A B : Finset (I × Bool)) (fixed : Finset I) : Prop :=
  ∀ l r : NNF I, l.atoms = A → r.atoms = B →
    (∃ x y, Agree fixed x y ∧ l.eval x = true ∧ r.eval y = true) →
    ∃ w, l.eval w = true ∧ r.eval w = true

theorem uniformJoin_iff (A B : Finset (I × Bool)) (fixed : Finset I) :
    UniformJoin A B fixed ↔ opposite A B ⊆ fixed := by
  constructor
  · intro complete v clash
    by_contra omitted
    obtain ⟨p, pos, neg⟩ := mem_opposite.mp clash
    obtain ⟨l, lAtoms, evalL⟩ := literal_with_atoms A v p pos
    obtain ⟨r, rAtoms, evalR⟩ := literal_with_atoms B v (!p) neg
    let x := fun i => if i = v then p else false
    let y := fun i => if i = v then !p else false
    have agree : Agree fixed x y := by
      intro i hi
      have diff : i ≠ v := fun same => omitted (same ▸ hi)
      simp [x, y, diff]
    obtain ⟨w, bothL, bothR⟩ := complete l r lAtoms rAtoms
      ⟨x, y, agree, by simp [evalL, x], by simp [evalR, y]⟩
    have impossible : p = !p :=
      (beq_iff_eq.mp ((evalL w).symm.trans bothL)).symm.trans
        (beq_iff_eq.mp ((evalR w).symm.trans bothR))
    cases p <;> contradiction
  · rintro covered l r lAtoms rAtoms ⟨x, y, share, lTrue, rTrue⟩
    have hides : Agree (clashes l r) x y := by
      intro v hv
      apply share
      apply covered
      simpa only [clashes, lAtoms, rAtoms] using hv
    obtain ⟨w, _, fromLeft, fromRight⟩ :=
      glue l r ∅ (fun _ => false) x y (by simp [Agree]) (by simp [Agree]) hides
    exact ⟨w, l.preserve_true x w fromLeft lTrue, r.preserve_true y w fromRight rTrue⟩

end PolarityProjection

#print axioms PolarityProjection.uniformJoin_iff
