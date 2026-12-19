import BooleanWitnessAlgebra
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-! Degree bounds for affine law tests after a guard chosen later. -/
namespace BooleanWitnessAlgebra.Conditional

open AffinePivotDefect Finset
open scoped BigOperators

variable {I : Type} [DecidableEq I] [Fintype I]

abbrev Point (I : Type) := I → F₂
abbrev Form (I : Type) := Point I →ᵃ[F₂] F₂

def On (guards : List (Form I)) (a : Point I) : Prop :=
  ∀ f ∈ guards, f a = 0

def zeroGuard (guards : List (Form I)) (q : Form I) (s : Finset I) : Prop :=
  On guards (bitVector s) → q (bitVector s) = 0

def LawOn (sample : Set (Finset I)) (guards : List (Form I)) (q : Form I) : Prop :=
  ∀ s ∈ sample, zeroGuard guards q s

private def constant (a : F₂) : Coefficients I := monomial ∅ a

omit [Fintype I] in
private theorem constant_at (a : F₂) (s : Finset I) : evaluate (constant a) s = a := by
  simp [constant,evaluate_monomial]

omit [Fintype I] in
private theorem constant_degree (a : F₂) : DegreeLE (constant a : Coefficients I) 1 := by
  intro s high
  exact monomial_degree ∅ a s (by simpa using (Nat.zero_lt_of_lt high))

def affineCoefficients (a : Form I) : Coefficients I :=
  linearCoefficients a.linear + constant (a 0)

theorem affine_degree (a : Form I) : DegreeLE (affineCoefficients a) 1 := by
  intro s high
  change linearCoefficients a.linear s + constant (a 0) s = 0
  rw [linearCoefficients_degree a.linear s high,constant_degree (a 0) s high,add_zero]

theorem affine_at (a : Form I) (s : Finset I) : evaluate (affineCoefficients a) s = a (bitVector s) := by
  rw [affineCoefficients,evaluate_add,evaluate_linearCoefficients,constant_at]
  have eval := a.map_vadd (0 : Point I) (bitVector s)
  change a (bitVector s + 0) = a.linear (bitVector s) + a 0 at eval
  rw [add_zero] at eval
  exact eval.symm

def guardPolynomial : List (Form I) → Coefficients I
  | [] => constant 1
  | g :: tail => multiply (constant 1 + affineCoefficients g) (guardPolynomial tail)

private theorem guard_degree (guards : List (Form I)) :
    DegreeLE (guardPolynomial guards) guards.length := by
  induction guards with
  | nil => exact monomial_degree ∅ 1
  | cons g tail ih =>
    have first : DegreeLE (constant 1 + affineCoefficients g) 1 := by
      intro s high
      change constant 1 s + affineCoefficients g s = 0
      rw [constant_degree 1 s high,affine_degree g s high,add_zero]
    simpa only [guardPolynomial,List.length_cons,Nat.add_comm] using multiply_degree first ih

open scoped Classical in
private theorem guard_at (guards : List (Form I)) (s : Finset I) :
    evaluate (guardPolynomial guards) s = if On guards (bitVector s) then 1 else 0 := by
  classical
  induction guards with
  | nil => simp [guardPolynomial,constant_at,On]
  | cons g tail ih =>
    rw [guardPolynomial,evaluate_multiply,evaluate_add,constant_at,affine_at,ih]
    have shape : On (g :: tail) (bitVector s) ↔ g (bitVector s) = 0 ∧ On tail (bitVector s) := by
      simp [On]
    simp only [shape]
    rcases bit_cases (g (bitVector s)) with zero | one
    · simp [zero]
    · rw [one]
      have char : (1 : F₂) + 1 = 0 := by decide
      simp [char]

def violation (guards : List (Form I)) (q : Form I) : Coefficients I :=
  multiply (guardPolynomial guards) (affineCoefficients q)

theorem violation_degree (guards : List (Form I)) (q : Form I) :
    DegreeLE (violation guards q) (guards.length + 1) :=
  multiply_degree (guard_degree guards) (affine_degree q)

theorem violation_zero (guards : List (Form I)) (q : Form I) (s : Finset I) :
    evaluate (violation guards q) s = 0 ↔ zeroGuard guards q s := by
  classical
  rw [violation,evaluate_multiply,guard_at,affine_at]
  by_cases gate : On guards (bitVector s) <;> simp [zeroGuard,gate]

/-- Equality of all degree-`k+1` tests preserves affine laws under any `k` later guards. -/
theorem transfer {samples target : Set (Finset I)} {k : Nat}
    (spans : ∀ p : Coefficients I, DegreeLE p (k + 1) →
      (∀ s ∈ samples, evaluate p s = 0) → ∀ s ∈ target, evaluate p s = 0)
    {guards : List (Form I)} (bounded : guards.length ≤ k) {q : Form I}
    (holds : LawOn samples guards q) : LawOn target guards q := by
  have degree : DegreeLE (violation guards q) (k + 1) :=
    fun s high => violation_degree guards q s (lt_of_le_of_lt (Nat.add_le_add_right bounded 1) high)
  intro s used
  exact (violation_zero guards q s).mp
    (spans _ degree (fun t ht => (violation_zero guards q t).mpr (holds t ht)) s used)

omit [Fintype I] in
private theorem coefficient_zero_of_small {p : Coefficients I} {d : Nat}
    (degree : DegreeLE p d) (zero : ∀ s : Finset I, s.card ≤ d → evaluate p s = 0) :
    p = 0 := by
  funext s
  refine s.strongInductionOn ?_
  intro s earlier
  by_cases size : s.card ≤ d
  · have proper : ∑ u ∈ s.powerset.erase s, p u = 0 := by
      apply Finset.sum_eq_zero
      intro u used
      obtain ⟨different,within⟩ := Finset.mem_erase.mp used
      exact earlier u (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp within,different⟩)
    have eval := zero s size
    unfold evaluate at eval
    rw [← Finset.sum_erase_add s.powerset p (Finset.mem_powerset_self _),proper,zero_add] at eval
    exact eval
  · exact degree s (Nat.lt_of_not_ge size)

theorem radius_exact {guards : List (Form I)} {k : Nat} (bounded : guards.length ≤ k) (q : Form I) :
    LawOn {s | s.card ≤ k + 1} guards q ↔ LawOn Set.univ guards q := by
  refine ⟨fun localLaw => transfer (k := k) ?_ bounded localLaw,fun full s _ => full s (Set.mem_univ _)⟩
  intro p degree vanishes s _
  have equal := coefficient_zero_of_small degree vanishes
  simp [equal]

/-- A chart can combine several independent lists of directions before a guard is known. -/
theorem chart_exact {W : Type} [AddCommGroup W] [Module F₂ W]
    (chart : Point I →ᵃ[F₂] W) {guards : List (W →ᵃ[F₂] F₂)} {k : Nat}
    (bounded : guards.length ≤ k) (q : W →ᵃ[F₂] F₂) :
    LawOn {s | s.card ≤ k + 1} (guards.map (·.comp chart)) (q.comp chart) ↔
      LawOn Set.univ (guards.map (·.comp chart)) (q.comp chart) :=
  radius_exact (by simpa using bounded) _

section Product

variable {J W V : Type} [DecidableEq J] [Fintype J]
  [AddCommGroup W] [Module F₂ W] [AddCommGroup V] [Module F₂ V]

def productChart (left : Point I →ᵃ[F₂] W) (right : Point J →ᵃ[F₂] V) :
    Point (I ⊕ J) →ᵃ[F₂] (W × V) :=
  (left.comp (AffineMap.pi (fun i : I => AffineMap.proj (k := F₂) (Sum.inl i)))).prod
    (right.comp (AffineMap.pi (fun j : J => AffineMap.proj (k := F₂) (Sum.inr j))))

omit [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J] in
theorem productChart_apply (left : Point I →ᵃ[F₂] W) (right : Point J →ᵃ[F₂] V)
    (a : Point (I ⊕ J)) : productChart left right a = (left (a ∘ Sum.inl),right (a ∘ Sum.inr)) := rfl

theorem product_exact (left : Point I →ᵃ[F₂] W) (right : Point J →ᵃ[F₂] V)
    {guards : List ((W × V) →ᵃ[F₂] F₂)} {k : Nat} (bounded : guards.length ≤ k)
    (q : (W × V) →ᵃ[F₂] F₂) :
    LawOn {s | s.card ≤ k + 1} (guards.map (·.comp (productChart left right)))
      (q.comp (productChart left right)) ↔
    LawOn Set.univ (guards.map (·.comp (productChart left right))) (q.comp (productChart left right)) :=
  chart_exact (productChart left right) bounded q

end Product

end BooleanWitnessAlgebra.Conditional
