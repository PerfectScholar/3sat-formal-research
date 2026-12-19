import GuardedParityHull
import MixedBinaryParityReduction

/-! A SAT-preserving obstruction to affine propagation over bounded groups of binary guards. -/

namespace WideSelectorReduction

open AffinePivotDefect (F₂)
open AffineHullBlindCNF (Source sourceCNF decode)
open GuardedParityHull (Compatible models parityContext)
open BooleanWitnessCircuitCNF (asBit)
open Cslib.Logic.PL

variable {V : Type} {m r : Nat}

abbrev Selectors (m r : Nat) := Fin m × Fin (r + 3)
abbrev EncodedVariable (V : Type) (m r : Nat) := V ⊕ Selectors m r

def slot (i : Fin (r + 3)) : Fin 3 :=
  if small : i.val < 3 then ⟨i.val, small⟩ else 2

theorem slot_surjective (r : Nat) : Function.Surjective (@slot r) := by
  intro j
  refine ⟨⟨j.val, by omega⟩, ?_⟩
  simp [slot, j.isLt]

def guard (f : Source V m) : GuardedParityHull.Guard V (Fin m) (Fin (r + 3)) :=
  fun c i x => Literal.eval (decode x) (f c (slot i)) = true

theorem guard_feasible (f : Source V m) (c : Fin m) (i : Fin (r + 3)) :
    ∃ x, guard f c i x := by
  use fun _ => asBit (f c (slot i)).2
  cases h : (f c (slot i)).2 <;> simp [guard, Literal.eval, decode, asBit, h]

def binaryClause (f : Source V m) (c : Fin m) (i : Fin (r + 3)) :
    Clause (EncodedVariable V m r) :=
  [(.inr (c, i), false), (.inl (f c (slot i)).1, (f c (slot i)).2)]

def binaryPart (f : Source V m) (r : Nat) : CNF (EncodedVariable V m r) :=
  (List.finRange m).flatMap fun c => (List.finRange (r + 3)).map (binaryClause f c)

theorem binary_count (f : Source V m) (r : Nat) : (binaryPart f r).length = m * (r + 3) := by
  simp [binaryPart, List.length_flatMap]

theorem binary_width (f : Source V m) (r : Nat) :
    ∀ row ∈ binaryPart f r, row.length = 2 := by
  intro row listed
  obtain ⟨c, _, chosen⟩ := List.mem_flatMap.mp listed
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp chosen
  rfl

def assembled (x : V → F₂) (s : Fin m → Fin (r + 3) → F₂) : EncodedVariable V m r → Bool :=
  Sum.elim (decode x) (fun p => decide (s p.1 p.2 = 1))

theorem binary_clause_eval (f : Source V m) (c : Fin m) (i : Fin (r + 3))
    (x : V → F₂) (s : Fin m → Fin (r + 3) → F₂) :
    (binaryClause f c i).eval (assembled x s) = true ↔ (s c i = 1 → guard f c i x) := by
  by_cases h : s c i = 1 <;> simp [binaryClause, assembled, guard, Literal.eval, h]

theorem binary_part_eval (f : Source V m) (x : V → F₂) (s : Fin m → Fin (r + 3) → F₂) :
    (binaryPart f r).eval (assembled x s) = true ↔
      Compatible (guard f) (fun _ _ => True) (x, s) := by
  rw [binaryPart, CNF.eval_flatMap_eq_true_iff]
  simp only [CNF.eval_map_eq_true_iff, List.mem_finRange, true_implies, binary_clause_eval, Compatible]

theorem source_eval (f : Source V m) (x : V → Bool) :
    (sourceCNF f).eval x = true ↔ ∀ c, ∃ i, Literal.eval x (f c i) = true := by
  have three : (List.finRange 3 : List (Fin 3)) = [0, 1, 2] := by decide
  have listed (c : Fin m) : [f c 0, f c 1, f c 2] = (List.finRange 3).map (f c) := by
    rw [three]
    rfl
  rw [sourceCNF, CNF.eval_map_eq_true_iff]
  simp only [List.mem_finRange, true_implies]
  apply forall_congr'
  intro c
  rw [listed]
  simp [Clause.eval, List.any_map]

theorem partial_projection (f : Source V m) (selected : Finset (Selectors m r)) (x : V → F₂) :
    (∃ s : Fin m → Fin (r + 3) → F₂, (x, s) ∈ models (guard f) (fun c i => (c, i) ∈ selected)) ↔
      ∀ c, (∀ i : Fin (r + 3), (c, i) ∈ selected) → ∃ j, Literal.eval (decode x) (f c j) = true := by
  classical
  rw [GuardedParityHull.projection_iff]
  constructor
  · intro possible c complete
    obtain ⟨i, h⟩ := possible c
    exact ⟨slot i, h.resolve_left (fun missing => missing (complete i))⟩
  · intro holds c
    by_cases complete : ∀ i : Fin (r + 3), (c, i) ∈ selected
    · obtain ⟨j, good⟩ := holds c complete
      obtain ⟨i, rfl⟩ := slot_surjective r j
      exact ⟨i, Or.inr good⟩
    · push Not at complete
      obtain ⟨i, missing⟩ := complete
      exact ⟨i, Or.inl missing⟩

theorem full_projection (f : Source V m) (r : Nat) (x : V → F₂) :
    (∃ s : Fin m → Fin (r + 3) → F₂,
      (x, s) ∈ parityContext V (Fin m) (Fin (r + 3)) ∧
      (binaryPart f r).eval (assembled x s) = true) ↔
    (sourceCNF f).eval (decode x) = true := by
  rw [source_eval]
  have full := partial_projection f (Finset.univ : Finset (Selectors m r)) x
  simpa [models, binary_part_eval] using full

theorem full_satisfiability (f : Source V m) (r : Nat) :
    (∃ x : V → F₂, ∃ s : Fin m → Fin (r + 3) → F₂,
      (x, s) ∈ parityContext V (Fin m) (Fin (r + 3)) ∧
      (binaryPart f r).eval (assembled x s) = true) ↔
    ∃ x : V → Bool, (sourceCNF f).eval x = true := by
  constructor
  · rintro ⟨x, h⟩
    exact ⟨decode x, (full_projection f r x).mp h⟩
  · rintro ⟨x, h⟩
    use fun v => asBit (x v)
    apply (full_projection f r _).mpr
    have decoding : decode (fun v => asBit (x v)) = x := by
      funext v
      cases hx : x v <;> simp [decode, asBit, hx]
    rwa [decoding]

theorem hole_of_small (selected : Finset (Selectors m r))
    (small : selected.card < r + 3) (c : Fin m) : ∃ i, (c, i) ∉ selected := by
  by_contra! all
  have inject : Function.Injective (@Prod.mk (Fin m) (Fin (r + 3)) c) :=
    fun _ _ eq => congrArg Prod.snd eq
  have inside : Finset.univ.image (Prod.mk c) ⊆ selected := by
    intro p there
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp there
    exact all i
  have size := Finset.card_le_card inside
  rw [Finset.card_image_of_injective _ inject, Finset.card_univ, Fintype.card_fin] at size
  omega

def compressSelectors (s : Fin m → Fin (r + 3) → F₂) (c : Fin m) (j : Fin 3) : F₂ :=
  ∑ i, if slot i = j then s c i else 0

def selectorQuotient : (Fin m → Fin (r + 3) → F₂) →ₗ[F₂] (Fin m → Fin 3 → F₂) where
  toFun := compressSelectors
  map_add' s t := by
    funext c j
    change (∑ i, if slot i = j then s c i + t c i else 0) =
      (∑ i, if slot i = j then s c i else 0) + (∑ i, if slot i = j then t c i else 0)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases same : slot i = j <;> simp [same]
  map_smul' k s := by
    funext c j
    change (∑ i, if slot i = j then k • s c i else 0) =
      k • (∑ i, if slot i = j then s c i else 0)
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases same : slot i = j <;> simp [same]

theorem compress_sum (s : Fin m → Fin (r + 3) → F₂) (c : Fin m) :
    (∑ j, compressSelectors s c j) = ∑ i, s c i := by
  unfold compressSelectors
  rw [Finset.sum_comm]
  simp [eq_comm]

def expandSelectors (s : Fin m → Fin 3 → F₂) (c : Fin m) (i : Fin (r + 3)) : F₂ :=
  if early : i.val < 3 then s c ⟨i.val, early⟩ else 0

theorem compress_expand (s : Fin m → Fin 3 → F₂) :
    compressSelectors (@expandSelectors m r s) = s := by
  funext c j
  unfold compressSelectors
  let representative : Fin (r + 3) := ⟨j.val, by omega⟩
  rw [Finset.sum_eq_single representative]
  · simp [representative, slot, expandSelectors, j.isLt]
  · intro i _ different
    by_cases early : i.val < 3
    · have differentSlot : slot i ≠ j := by
        intro same
        apply different
        apply Fin.ext
        simpa [slot, early, representative] using congrArg Fin.val same
      simp [differentSlot]
    · simp [expandSelectors, early]
  · simp

def shortGuard (f : Source V m) : GuardedParityHull.Guard V (Fin m) (Fin 3) :=
  fun c j x => Literal.eval (decode x) (f c j) = true

theorem compressed_models (f : Source V m) (x : V → F₂) (s : Fin m → Fin 3 → F₂) :
    (∃ t : Fin m → Fin (r + 3) → F₂,
      (x, t) ∈ models (guard f) (fun _ _ => True) ∧ selectorQuotient t = s) ↔
    (x, s) ∈ models (shortGuard f) (fun _ _ => True) := by
  constructor
  · rintro ⟨t, ⟨parity, allowed⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · intro c
      exact (compress_sum t c).trans (parity c)
    · intro c j _ active
      by_contra falseLiteral
      have termZero (i : Fin (r + 3)) : (if slot i = j then t c i else 0) = 0 := by
        split
        next same =>
          rcases AffinePivotDefect.bit_cases (t c i) with zero | one
          · exact zero
          · have positive := allowed c i trivial one
            exact (falseLiteral (by simpa [guard, shortGuard, same] using positive)).elim
        next => rfl
      have oneSum : compressSelectors t c j = 1 := active
      simp [compressSelectors, termZero] at oneSum
  · rintro ⟨parity, allowed⟩
    let t : Fin m → Fin (r + 3) → F₂ := expandSelectors s
    have restores : compressSelectors t = s := compress_expand s
    refine ⟨t, ⟨?_, ?_⟩, restores⟩
    · intro c
      change (∑ i, t c i) = 1
      rw [← compress_sum, restores]
      exact parity c
    · intro c i _ active
      by_cases early : i.val < 3
      · exact allowed c (slot i) trivial (by simpa [slot, t, expandSelectors, early] using active)
      · simp [t, expandSelectors, early] at active

variable [Fintype V] [DecidableEq V]

theorem bounded_hull (f : Source V m) (selected : Finset (Selectors m r))
    (small : selected.card < r + 3) :
    affineSpan F₂ (models (guard f) (fun c i => (c, i) ∈ selected)) =
      parityContext V (Fin m) (Fin (r + 3)) := by
  choose hole missing using hole_of_small selected small
  exact GuardedParityHull.hull_eq_context _ _ (guard_feasible f) hole missing

theorem bounded_rounds_fixed {W : Type} [AddCommGroup W] [Module F₂ W]
    (f : Source V m)
    (blocks : List (AffineHullPropagation.Block (GuardedParityHull.Assignment V (Fin m) (Fin (r + 3))) W))
    (bounded : ∀ b ∈ blocks, ∃ selected : Finset (Selectors m r), selected.card < r + 3 ∧
      ∀ a, b.view a ∈ b.allowed ↔ Compatible (guard f) (fun c i => (c, i) ∈ selected) a)
    (round : Nat) :
    AffineHullPropagation.rounds blocks (parityContext V (Fin m) (Fin (r + 3))) round =
      parityContext V (Fin m) (Fin (r + 3)) := by
  have fixed := (AffineHullPropagation.sweep_fixed_iff blocks _).mpr (by
    intro b member
    obtain ⟨selected, small, faithful⟩ := bounded b member
    choose hole missing using hole_of_small selected small
    exact GuardedParityHull.tighten_fixed _ _ (guard_feasible f) hole missing b faithful)
  induction round with
  | zero => rfl
  | succ n ih =>
    rw [AffineHullPropagation.rounds, ih, fixed]

end WideSelectorReduction

#print axioms WideSelectorReduction.partial_projection
#print axioms WideSelectorReduction.binary_count
#print axioms WideSelectorReduction.full_satisfiability
#print axioms WideSelectorReduction.compressed_models
#print axioms WideSelectorReduction.bounded_hull
#print axioms WideSelectorReduction.bounded_rounds_fixed
