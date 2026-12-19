import PolarityRejectionParityCNF
import AffineHullBlindCNF
import ImplicationAffineHull

/-! An exact projection of ternary clauses into binary clauses plus ternary parity rows. -/

namespace MixedBinaryParityReduction

open AffinePivotDefect (F₂)
open BooleanWitnessCircuitCNF (asBit)
open AffineHullBlindCNF (Source sourceCNF decode)
open Cslib.Logic.PL

abbrev SelectorVariable (V : Type) (m : Nat) := V ⊕ (Fin m × Fin 3)

variable {V : Type} {m : Nat}

def parity (s : Fin 3 → Bool) : Prop := asBit (s 0) + asBit (s 1) + asBit (s 2) = 1

private theorem selection_equiv (q : Fin 3 → Bool) :
    (∃ s : Fin 3 → Bool, parity s ∧ ∀ i, s i = true → q i = true) ↔
      ∃ i, q i = true := by
  have all : ∀ q : Fin 3 → Bool,
      (∃ s : Fin 3 → Bool, parity s ∧ ∀ i, s i = true → q i = true) ↔
        ∃ i, q i = true := by
    unfold parity
    decide
  exact all q

def binaryClause (f : Source V m) (c : Fin m) (i : Fin 3) : Clause (SelectorVariable V m) :=
  [(.inr (c, i), false), (.inl (f c i).1, (f c i).2)]

def binaryPart (f : Source V m) : CNF (SelectorVariable V m) :=
  (List.finRange m).flatMap fun c => (List.finRange 3).map (binaryClause f c)

theorem binary_count (f : Source V m) : (binaryPart f).length = 3 * m := by
  simp [binaryPart, List.length_flatMap, Nat.mul_comm]

theorem binary_width (f : Source V m) :
    ∀ row ∈ binaryPart f, row.length = 2 := by
  intro row listed
  obtain ⟨c, _, chosen⟩ := List.mem_flatMap.mp listed
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp chosen
  rfl

private theorem binaryClause_eval (f : Source V m) (x : V → Bool) (s : Fin m × Fin 3 → Bool)
    (c : Fin m) (i : Fin 3) :
    (binaryClause f c i).eval (Sum.elim x s) = true ↔
      (s (c, i) = true → Literal.eval x (f c i) = true) := by
  cases h : s (c, i) <;> simp [binaryClause, h]

private theorem binaryPart_eval (f : Source V m) (x : V → Bool) (s : Fin m × Fin 3 → Bool) :
    (binaryPart f).eval (Sum.elim x s) = true ↔
      ∀ c i, s (c, i) = true → Literal.eval x (f c i) = true := by
  rw [binaryPart, CNF.eval_flatMap_eq_true_iff]
  simp only [CNF.eval_map_eq_true_iff, List.mem_finRange, true_implies, binaryClause_eval]

private theorem source_eval (f : Source V m) (x : V → Bool) :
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

theorem mixed_projection (f : Source V m) (x : V → Bool) :
    (∃ s : Fin m × Fin 3 → Bool,
      (binaryPart f).eval (Sum.elim x s) = true ∧ ∀ c, parity (fun i => s (c, i))) ↔
      (sourceCNF f).eval x = true := by
  rw [source_eval]
  constructor
  · rintro ⟨s, binary, rowParity⟩ c
    have allowed := (binaryPart_eval f x s).mp binary c
    exact (selection_equiv (fun i => Literal.eval x (f c i))).mp
      ⟨fun i => s (c, i), rowParity c, allowed⟩
  · intro source
    have eachRow : ∀ c : Fin m, ∃ s : Fin 3 → Bool, parity s ∧
        ∀ i, s i = true → Literal.eval x (f c i) = true :=
      fun c => (selection_equiv (fun i => Literal.eval x (f c i))).mpr (source c)
    choose selected odd respects using eachRow
    exact ⟨fun pair => selected pair.1 pair.2,
      (binaryPart_eval f x _).mpr respects, odd⟩

theorem binary_part_full_hull [Fintype V] [DecidableEq V] (f : Source V m) :
    affineSpan F₂ {x : SelectorVariable V m → F₂ | (binaryPart f).eval (decode x) = true} = ⊤ := by
  have exactAt (x : SelectorVariable V m → F₂) :
      (binaryPart f).eval (decode x) = true ↔
        ∀ c i, decode x (.inr (c, i)) = true →
          Literal.eval (fun v => decode x (.inl v)) (f c i) = true := by
    have split : decode x = Sum.elim (fun v => decode x (.inl v)) (fun k => decode x (.inr k)) := by
      funext z
      cases z <;> rfl
    conv_lhs => rw [split]
    exact binaryPart_eval _ _ _
  have atZero : (binaryPart f).eval (decode (0 : SelectorVariable V m → F₂)) = true := by
    apply (exactAt _).mpr
    simp [decode]
  apply ImplicationAffineHull.span_top_of_toggles _ ⟨0, atZero⟩
  intro spot
  cases spot with
  | inl orig =>
    let upper : SelectorVariable V m → F₂ := Pi.single (.inl orig) 1
    refine ⟨0, atZero, upper, ?_, ?_⟩
    · apply (exactAt _).mpr
      simp [upper, decode, Pi.single_apply]
    · exact sub_zero _
  | inr slot =>
    let lower : SelectorVariable V m → F₂ := Sum.elim (fun _ => asBit (f slot.1 slot.2).2) (fun _ => 0)
    let pulse : SelectorVariable V m → F₂ := Pi.single (.inr slot) 1
    refine ⟨lower, ?_, lower + pulse, ?_, ?_⟩
    · apply (exactAt _).mpr
      simp [lower, decode]
    · apply (exactAt _).mpr
      intro c i selected
      have loc : (c, i) = slot := by
        by_contra other
        simp [decode, lower, pulse, other] at selected
      subst slot
      cases sign : (f c i).2 <;>
        simp [Literal.eval, decode, lower, pulse, asBit, sign]
    · change lower + pulse - lower = pulse
      abel

end MixedBinaryParityReduction

#print axioms MixedBinaryParityReduction.binary_count
#print axioms MixedBinaryParityReduction.mixed_projection
#print axioms MixedBinaryParityReduction.binary_part_full_hull
