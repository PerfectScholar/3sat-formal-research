import SignedImplicationModels
import Mathlib.Data.Fintype.Quotient

/-! All affine consequences of a satisfiable signed implication system. -/

namespace SignedImplication

open AffinePivotDefect (F₂ bit_cases)
open ImplicationAffineHull AffineSubspace
open scoped BigOperators

variable {L : Type} (g : Graph L)

def Inferred (x : L → F₂) : Prop :=
  OppositeValues g x ∧
    (∀ a b, Same g a b → x a = x b) ∧
    ∀ a, Path g a (g.opposite a) → x a = 0

def inferredSpace : AffineSubspace F₂ (L → F₂) where
  carrier := {x | Inferred g x}
  smul_vsub_vadd_mem' := by
    intro s x y z hx hy hz
    change Inferred g (s • (x - y) + z)
    refine ⟨?_, ?_, ?_⟩
    · intro a
      change s * (x (g.opposite a) - y (g.opposite a)) + z (g.opposite a) =
        1 - (s * (x a - y a) + z a)
      rw [hx.1, hy.1, hz.1]
      ring
    · intro a b related
      change s * (x a - y a) + z a = s * (x b - y b) + z b
      rw [hx.2.1 a b related, hy.2.1 a b related, hz.2.1 a b related]
    · intro a forced
      change s * (x a - y a) + z a = 0
      rw [hx.2.2 a forced, hy.2.2 a forced, hz.2.2 a forced]
      simp

theorem model_inferred {x : L → F₂} (valid : Model g x) : Inferred g x :=
  ⟨valid.1, fun a b same => (strong_component_iff_equal g.edge a b).mp same _ valid.2,
    fun _ => path_forces_zero g valid⟩

theorem differences_constant {x y : L → F₂} (hx : Inferred g x) (hy : Inferred g y)
    {a b : L} (related : Pair g a b) : (x - y) a = (x - y) b := by
  change x a - y a = x b - y b
  rcases related with same | other
  · rw [hx.2.1 a b same, hy.2.1 a b same]
  · rw [← hx.2.1 _ _ other, ← hy.2.1 _ _ other, hx.1 a, hy.1 a]
    rcases bit_cases (x a) with h | h <;> rcases bit_cases (y a) with k | k <;>
      rw [h, k] <;> decide

private theorem true_if_reverse_path {x : L → F₂} (fits : Inferred g x)
    {a : L} (forced : Path g (g.opposite a) a) : x a = 1 := by
  have backwards : Path g (g.opposite a) (g.opposite (g.opposite a)) := by simpa using forced
  have hn := fits.2.2 _ backwards
  rw [fits.1 a] at hn
  exact (sub_eq_zero.mp hn).symm

theorem free_of_difference {x y : L → F₂} (hx : Inferred g x) (hy : Inferred g y)
    {a : L} (different : (x - y) a ≠ 0) : Free g a := by
  constructor
  · intro forced
    apply different
    change x a - y a = 0
    rw [hx.2.2 a forced, hy.2.2 a forced, sub_self]
  · intro forced
    apply different
    change x a - y a = 0
    rw [true_if_reverse_path g hx forced, true_if_reverse_path g hy forced, sub_self]

abbrev Classes := Quotient (pairSetoid g)

def classOf (a : L) : Classes g := Quotient.mk _ a

private theorem represents (c : Classes g) (u : L) : Pair g c.out u ↔ c = classOf g u := by
  have chosen : classOf g c.out = c := Quotient.out_eq c
  constructor
  · intro related
    exact chosen.symm.trans (Quotient.sound related)
  · intro same
    exact Quotient.exact (chosen.trans same)

theorem affine_hull_exact [Fintype L] (base : L → F₂) (valid : Model g base) :
    affineSpan F₂ {x | Model g x} = inferredSpace g := by
  classical
  let hull := affineSpan F₂ {x | Model g x}
  let _ : Fintype (Classes g) := Fintype.ofSurjective (classOf g) Quotient.mk_surjective
  have keep : hull ≤ inferredSpace g := affineSpan_le.mpr (fun _ h => model_inferred g h)
  apply le_antisymm keep
  intro x contains
  have fits : Inferred g x := contains
  have baseline := model_inferred g valid
  have coordinate (c : Classes g) (u : L) :
      indicator g c.out u = if c = classOf g u then 1 else 0 := by
    simp only [indicator, represents]
  have sum : (∑ c : Classes g, (x - base) c.out • indicator g c.out) = x - base := by
    funext u
    rw [Finset.sum_apply]
    calc
      _ = ∑ c : Classes g, if c = classOf g u then (x - base) c.out else 0 := by
        apply Finset.sum_congr rfl
        intro c _
        rw [Pi.smul_apply, coordinate]
        split <;> simp [smul_eq_mul]
      _ = (x - base) (classOf g u).out := by simp
      _ = _ := differences_constant g fits baseline ((represents g (classOf g u) u).mpr rfl)
  have inDirection : x - base ∈ hull.direction := by
    rw [← sum]
    apply Submodule.sum_mem
    intro c _
    by_cases zero : (x - base) c.out = 0
    · simp [zero]
    · have free := free_of_difference g fits baseline zero
      obtain ⟨a, b, aModel, bModel, direction⟩ := toggle_pair g valid c.out free
      have h := AffineSubspace.vsub_mem_direction
        (show a ∈ hull from subset_affineSpan _ _ aModel)
        (show b ∈ hull from subset_affineSpan _ _ bModel)
      change a - b ∈ hull.direction at h
      rw [direction] at h
      exact hull.direction.smul_mem _ h
  have realized := AffineSubspace.vadd_mem_of_mem_direction inDirection
    (show base ∈ hull from subset_affineSpan _ _ valid)
  change x - base + base ∈ hull at realized
  simpa only [sub_add_cancel] using realized

end SignedImplication

#print axioms SignedImplication.affine_hull_exact
