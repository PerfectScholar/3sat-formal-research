import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Fixed features whose affine hull answers every complete pin require an affine basis of rows. -/
namespace CanonicalResidual.PinSummary

open scoped BigOperators

abbrev Field := ZMod 2

abbrev Features (A B : Type) := A → B → Field

def summary {A B : Type} (f : Features A B) (rows : Set A) :
    AffineSubspace Field (B → Field) := affineSpan Field (f '' rows)

def without {A : Type} (a : A) : Set A := {b | b ≠ a}

theorem span_eq_after_drop_iff {A B : Type} (f : Features A B) (a : A) :
    summary f Set.univ = summary f (without a) ↔ f a ∈ summary f (without a) := by
  constructor
  · intro equal
    rw [← equal]
    exact subset_affineSpan Field _ ⟨a,Set.mem_univ _,rfl⟩
  · intro inside
    apply le_antisymm
    · apply affineSpan_le.mpr
      rintro _ ⟨b,_,rfl⟩
      by_cases eq : b = a
      · simpa [eq] using inside
      · exact subset_affineSpan Field _ ⟨b,eq,rfl⟩
    · exact affineSpan_mono Field (Set.image_mono (Set.subset_univ _))

theorem span_erase_mem_of_relation {A B : Type} [DecidableEq A] (f : Features A B)
    {s : Finset A} (w : A → Field) (total : s.sum w = 0)
    (zero : ∑ b ∈ s, w b • f b = 0) {a : A} (seen : a ∈ s) (nz : w a ≠ 0) :
    f a ∈ summary f (↑(s.erase a) : Set A) := by
  classical
  have twoValues : ∀ x : Field, x = 0 ∨ x = 1 := by decide
  have bit : w a = 1 := (twoValues (w a)).resolve_left nz
  let rest := s.erase a
  have mass : ∑ b ∈ rest, w b = -w a := by
    have whole := Finset.sum_erase_add s w seen
    rw [total] at whole
    exact eq_neg_of_add_eq_zero_left whole
  have moments : ∑ b ∈ rest, w b • f b = -(w a • f a) := by
    have whole := Finset.sum_erase_add s (fun b => w b • f b) seen
    rw [zero] at whole
    exact eq_neg_of_add_eq_zero_left whole
  have normalized : ∑ b ∈ rest, w b = 1 := by
    rw [mass,bit]
    decide
  have model : ∑ b ∈ rest, w b • f b = f a := by
    rw [moments,bit,one_smul]
    have negFixed : ∀ x : Field, -x = x := by decide
    exact funext (fun i => negFixed (f a i))
  have inside := affineCombination_mem_affineSpan_image normalized
    (s' := (↑rest : Set A)) (fun _ hb absent => False.elim (absent hb)) f
  rw [rest.affineCombination_eq_linear_combination f w normalized,model] at inside
  exact inside

theorem independent_of_distinct_drops {A B : Type} (f : Features A B)
    (distinct : ∀ a, summary f Set.univ ≠ summary f (without a)) :
    AffineIndependent Field f := by
  classical
  apply affineIndependent_iff.mpr
  intro s w total zero a seen
  by_contra nz
  have inside := span_erase_mem_of_relation f w total zero seen nz
  have rest : (↑(s.erase a) : Set A) ⊆ without a := fun _ used => Finset.ne_of_mem_erase used
  exact distinct a ((span_eq_after_drop_iff f a).mpr
    (affineSpan_mono Field (Set.image_mono rest) inside))

theorem decodes_every_relation_iff {A B : Type} (f : Features A B) :
    (∃ read : AffineSubspace Field (B → Field) → A → Prop,
      ∀ (rows : Set A) a, read (summary f rows) a ↔ a ∈ rows) ↔ AffineIndependent Field f := by
  constructor
  · rintro ⟨read,correct⟩
    apply independent_of_distinct_drops f
    intro a eq
    have hit := (correct Set.univ a).mpr (Set.mem_univ _)
    rw [eq] at hit
    exact (correct (without a) a).mp hit rfl
  · intro independent
    exact ⟨fun s a => f a ∈ s,fun rows a => independent.mem_affineSpan_iff a rows⟩

theorem coordinate_lower {A B : Type} [Fintype A] [Fintype B] (f : Features A B)
    (distinct : ∀ a, summary f Set.univ ≠ summary f (without a)) :
    Fintype.card A ≤ Fintype.card B + 1 := by
  have rank := (independent_of_distinct_drops f distinct).card_le_finrank_succ
  have bound := Submodule.finrank_le (vectorSpan Field (Set.range f))
  rw [Module.finrank_pi] at bound
  exact rank.trans (Nat.add_le_add_right bound 1)

theorem cube_collision {I B : Type} [Fintype I] [Fintype B] (f : Features (I → Bool) B)
    (small : Fintype.card B + 1 < 2 ^ Fintype.card I) :
    ∃ a, summary f Set.univ = summary f (without a) := by
  classical
  by_contra no
  have bound := coordinate_lower f (fun a eq => no ⟨a,eq⟩)
  rw [Fintype.card_fun, Fintype.card_bool] at bound
  exact (not_lt_of_ge bound) small

def indicator {A : Type} [DecidableEq A] (anchor : A) : Features A {a : A // a ≠ anchor} :=
  fun a i => if a = i.val then 1 else 0

theorem indicator_independent {A : Type} [DecidableEq A] (anchor : A) :
    AffineIndependent Field (indicator anchor) := by
  classical
  apply affineIndependent_iff.mpr
  intro s w total moments
  have others (a : A) (used : a ∈ s) (away : a ≠ anchor) : w a = 0 := by
    have coord := congrFun moments (⟨a,away⟩ : {x : A // x ≠ anchor})
    simpa [indicator, Pi.smul_apply, smul_eq_mul, mul_ite, Finset.sum_ite_eq', used] using coord
  intro a used
  by_cases eq : a = anchor
  · subst a
    have erased : ∑ b ∈ s.erase anchor, w b = 0 := Finset.sum_eq_zero
      (fun b hb => others b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb))
    simpa [erased,total] using (Finset.sum_erase_add s w used)
  · exact others a used eq

theorem indicator_count {A : Type} [Fintype A] [DecidableEq A] (anchor : A) :
    Fintype.card {a : A // a ≠ anchor} = Fintype.card A - 1 := by
  rw [Fintype.card_subtype_compl (fun a : A => a = anchor)]
  congr 1

end CanonicalResidual.PinSummary
