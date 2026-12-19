import AffineCircuitProfile
import AffineProjectionBlowup
import Mathlib.Data.Fintype.BigOperators

/-! A chain with two interchangeable guarded equations per stage has one
odd minimal projected dependency for every choice of one row per stage.
Its extension relation also has a linear-size factored expression. -/

namespace AffineCircuitExplosion

open AffinePivotDefect AffineCircuitProfile Module Finset
open scoped BigOperators

abbrev Edge (n : Nat) := Option (Fin n × Bool)
abbrev Word (n : Nat) := Fin n → F₂

def row {n : Nat} (edge : Edge n) : Word n :=
  match edge with
  | none => fun _ => 1
  | some (i, _) => Pi.single i 1

def bias {n : Nat} (edge : Edge n) : F₂ :=
  match edge with
  | none => 1
  | some _ => 0

def supportOf {n : Nat} (choice : Fin n → Bool) : Finset (Edge n) :=
  insert none (univ.image fun i => some (i, choice i))

@[simp] theorem mem_support_none {n : Nat} (choice : Fin n → Bool) : none ∈ supportOf choice :=
  mem_insert_self _ _

@[simp] theorem mem_support_some {n : Nat} (choice : Fin n → Bool) (i : Fin n) (side : Bool) :
    some (i, side) ∈ supportOf choice ↔ side = choice i := by
  simp [supportOf, mem_image, Prod.mk.injEq, eq_comm]

theorem supportOf_injective (n : Nat) : Function.Injective (@supportOf n) := by
  intro a b equal
  funext i
  have seen : some (i, a i) ∈ supportOf a := (mem_support_some _ _ _).mpr rfl
  rw [equal] at seen
  exact (mem_support_some _ _ _).mp seen

private theorem coordinate_sum {n : Nat} (support : Finset (Edge n)) (i : Fin n) :
    (∑ edge ∈ support, row edge) i =
      (if none ∈ support then (1 : F₂) else 0) +
        (if some (i, false) ∈ support then 1 else 0) +
        (if some (i, true) ∈ support then 1 else 0) := by
  have point (edge : Edge n) :
      row edge i = (if edge = none then (1 : F₂) else 0) +
        (if edge = some (i, false) then 1 else 0) + (if edge = some (i, true) then 1 else 0) := by
    rcases edge with _ | ⟨j, side⟩
    · simp [row]
    · cases side <;> by_cases eq : i = j <;> simp [row, eq, eq_comm]
  rw [Finset.sum_apply]
  simp_rw [point, Finset.sum_add_distrib, Finset.sum_ite_eq']

private theorem bias_sum {n : Nat} (support : Finset (Edge n)) :
    (∑ edge ∈ support, bias edge) = if none ∈ support then 1 else 0 := by
  have point (edge : Edge n) : bias edge = if edge = none then 1 else 0 := by
    cases edge <;> simp [bias]
  simp_rw [point, Finset.sum_ite_eq']

private theorem stage_unique {n : Nat} {support : Finset (Edge n)}
    (closed : (∑ edge ∈ support, row edge) = 0) (terminal : none ∈ support) (i : Fin n) :
    some (i, false) ∈ support ↔ some (i, true) ∉ support := by
  have equation := congrFun closed i
  rw [coordinate_sum, ite_eq_left terminal] at equation
  by_cases left : some (i, false) ∈ support <;> by_cases right : some (i, true) ∈ support
  · have impossible : (1 : F₂) + 1 + 1 ≠ 0 := by decide
    exact False.elim (impossible (by
      simpa only [ite_eq_left left, ite_eq_left right, Pi.zero_apply] using equation))
  · simp [left, right]
  · simp [left, right]
  · have impossible : (1 : F₂) + 0 + 0 ≠ 0 := by decide
    exact False.elim (impossible (by
      simpa only [ite_eq_right left, ite_eq_right right, Pi.zero_apply] using equation))

/-- An odd dependency has exactly one alternative on each stage. -/
theorem classify_odd {n : Nat} (support : Finset (Edge n))
    (rowZero : (∑ edge ∈ support, row edge) = 0)
    (odd : (∑ edge ∈ support, bias edge) ≠ 0) :
    ∃ choice : Fin n → Bool, supportOf choice = support := by
  have terminal : none ∈ support := by
    by_contra absent
    rw [bias_sum, ite_eq_right absent] at odd
    exact odd rfl
  classical
  let choice (i : Fin n) := decide (some (i, true) ∈ support)
  refine ⟨choice, ?_⟩
  apply Finset.ext
  rintro (_ | ⟨i, side⟩)
  · simp [terminal]
  · rw [mem_support_some]
    cases side
    · rw [stage_unique rowZero terminal i]
      by_cases seen : some (i, true) ∈ support <;> simp [choice, seen]
    · simp [choice]

private theorem support_rows_zero {n : Nat} (choice : Fin n → Bool) :
    (∑ edge ∈ supportOf choice, row edge) = 0 := by
  funext i
  rw [coordinate_sum]
  cases h : choice i <;> simp [h, show (1 : F₂) + 1 = 0 from by decide]

theorem support_is_circuit {n : Nat} (choice : Fin n → Bool) :
    Circuit row (supportOf choice) := by
  refine ⟨⟨none, mem_support_none choice⟩, support_rows_zero choice, ?_⟩
  intro part strict nonempty zero
  have inside := strict.subset
  by_cases terminal : none ∈ part
  · have odd : (∑ edge ∈ part, bias edge) ≠ 0 := by simp [bias_sum, terminal]
    obtain ⟨other, exactSupports⟩ := classify_odd part zero odd
    have coincides : other = choice := by
      funext i
      have member : some (i, other i) ∈ part := exactSupports ▸ (mem_support_some _ _ _).mpr rfl
      exact (mem_support_some _ _ _).mp (inside member)
    rw [coincides] at exactSupports
    exact strict.ne exactSupports.symm
  · obtain ⟨edge, present⟩ := nonempty
    cases edge with
    | none => exact terminal present
    | some pair =>
      obtain ⟨i, side⟩ := pair
      have quote := congrFun zero i
      rw [coordinate_sum, ite_eq_right terminal, zero_add] at quote
      have same := (mem_support_some _ _ _).mp (inside present)
      have absent : some (i, !side) ∉ part := by
        intro contradictory
        have other := (mem_support_some _ _ _).mp (inside contradictory)
        cases side <;> simp_all
      cases side
      · have excluded : some (i, true) ∉ part := absent
        rw [ite_eq_left present, ite_eq_right excluded, add_zero] at quote
        exact one_ne_zero quote
      · have excluded : some (i, false) ∉ part := absent
        rw [ite_eq_right excluded, ite_eq_left present, zero_add] at quote
        exact one_ne_zero quote

def allOdd (n : Nat) : Finset (Finset (Edge n)) := univ.image supportOf

theorem odd_circuit_count (n : Nat) : (allOdd n).card = 2 ^ n := by
  rw [allOdd, card_image_of_injective _ (supportOf_injective n), card_univ]
  simp

def Active {n : Nat} (switches : Fin n → Bool → Bool) : Edge n → Prop
  | none => True
  | some (i, side) => switches i side = true

def Feasible {n : Nat} (switches : Fin n → Bool → Bool) : Prop :=
  ∃ w : Dual F₂ (Word n), ∀ e, Active switches e → w (row e) = bias e

/-- With two alternatives per stage, only a missing stage matters for
    feasibility. This factored test reads the switches once. -/
theorem feasible_iff_gap {n : Nat} (switches : Fin n → Bool → Bool) :
    Feasible switches ↔ ∃ i, switches i false = false ∧ switches i true = false := by
  constructor
  · rintro ⟨w, solved⟩
    by_contra noGap
    have each (i : Fin n) : ∃ side, switches i side = true := by
      by_cases off : switches i false = false
      · cases h : switches i true
        · exact False.elim (noGap ⟨i, off, h⟩)
        · exact ⟨true, h⟩
      · exact ⟨false, Bool.eq_true_of_not_eq_false off⟩
    choose choice enabled using each
    have sum := congrArg w (support_rows_zero choice)
    rw [map_sum, map_zero] at sum
    have eq : (∑ e ∈ supportOf choice, w (row e)) = ∑ e ∈ supportOf choice, bias e := by
      apply sum_congr rfl
      rintro (_ | ⟨i, side⟩) present
      · exact solved none trivial
      · exact solved (some (i, side)) (by
          change switches i side = true
          rw [(mem_support_some _ _ _).mp present]
          exact enabled i)
    rw [eq, bias_sum, ite_eq_left (mem_support_none _)] at sum
    exact one_ne_zero sum
  · rintro ⟨i, left, right⟩
    refine ⟨LinearMap.proj i, ?_⟩
    rintro (_ | ⟨j, side⟩) active
    · rfl
    · by_cases same : i = j
      · subst j
        cases side
        · exact False.elim (Bool.noConfusion (left.symm.trans active))
        · exact False.elim (Bool.noConfusion (right.symm.trans active))
      · simp [row, bias, same]

/-- Every individual odd circuit is needed by a catalog that answers
    infeasibility solely by testing whether a listed odd circuit is active. -/
theorem complete_odd_catalog_lower {n : Nat} (catalog : Finset (Finset (Edge n)))
    (sound : ∀ c ∈ catalog, (∑ edge ∈ c, row edge) = 0 ∧ (∑ edge ∈ c, bias edge) ≠ 0)
    (sufficient : ∀ switches, ¬ Feasible switches →
      ∃ c ∈ catalog, ∀ edge ∈ c, Active switches edge) :
    2 ^ n ≤ catalog.card := by
  rw [← odd_circuit_count]
  apply card_le_card
  intro c member
  obtain ⟨choice, _, rfl⟩ := mem_image.mp member
  let switches (i : Fin n) (side : Bool) := decide (side = choice i)
  have no : ¬ Feasible switches := by
    intro good
    obtain ⟨i, left, right⟩ := (feasible_iff_gap switches).mp good
    cases h : choice i <;> simp [switches, h] at left right
  obtain ⟨listed, present, enabled⟩ := sufficient switches no
  obtain ⟨other, same⟩ := classify_odd listed (sound listed present).1 (sound listed present).2
  have only : other = choice := by
    funext i
    have found : some (i, other i) ∈ listed := same ▸ (mem_support_some _ _ _).mpr rfl
    have valid := enabled _ found
    simpa [Active, switches] using valid
  rw [only] at same
  rwa [same]

def coordinateSwitches {n : Nat} (signature : AffineProjectionBlowup.Word n)
    (stage : Fin n) (side : Bool) : Bool :=
  decide ((if side then (signature stage).2 else (signature stage).1) = 0)

theorem coordinate_projection {n : Nat} (signature : AffineProjectionBlowup.Word n) :
    Feasible (coordinateSwitches signature) ↔ AffineProjectionBlowup.Goal signature := by
  rw [feasible_iff_gap]
  unfold AffineProjectionBlowup.Goal
  apply exists_congr
  intro stage
  have first := bit_cases (signature stage).1
  have second := bit_cases (signature stage).2
  rcases first with ha | ha <;> rcases second with hb | hb <;>
    simp [coordinateSwitches, AffineProjectionBlowup.both, Prod.ext_iff, ha, hb]

/-- If the same factored test is exported as an exact affine CNF solely on
    the selector coordinates, at least (3/2)^n clauses are necessary. -/
theorem affine_profile_clause_lower {n : Nat} (f : List (AffineProjectionBlowup.Clause n))
    (represents : ∀ signature, AffineProjectionBlowup.Holds f signature ↔
      Feasible (coordinateSwitches signature)) :
    3 ^ n ≤ f.length * 2 ^ n :=
  AffineProjectionBlowup.clauses_times_cube_bound f
    (fun signature => (represents signature).trans (coordinate_projection signature))

end AffineCircuitExplosion

#print axioms AffineCircuitExplosion.support_is_circuit
#print axioms AffineCircuitExplosion.feasible_iff_gap
#print axioms AffineCircuitExplosion.complete_odd_catalog_lower
#print axioms AffineCircuitExplosion.affine_profile_clause_lower
