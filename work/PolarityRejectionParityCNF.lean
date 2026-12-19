import PolarityRejectionParity

/-! Linear-size 3-CNF with a parity projection and a sharp literal-cover lower bound. -/

namespace PolarityProjection

open AffinePivotDefect (F₂ bit_cases)
open BooleanWitnessCircuitCNF (asBit asBit_eq_zero inputBits)
open Cslib.Logic.PL Finset
open scoped BigOperators

def xorRows {V : Type} (a b c : V) : CNF V :=
  [[(a, true), (b, true), (c, false)],
    [(a, true), (b, false), (c, true)],
    [(a, false), (b, true), (c, true)],
    [(a, false), (b, false), (c, false)]]

theorem xorRows_exact {V : Type} (x : V → Bool) (a b c : V) :
    (xorRows a b c).eval x = true ↔ x c = Bool.xor (x a) (x b) := by
  cases ha : x a <;> cases hb : x b <;> cases hc : x c <;>
    simp [xorRows, ha, hb, hc, Bool.xor]

abbrev ChainVariable (n : Nat) := Fin n ⊕ Fin (n + 1)

def parity3CNF (n : Nat) : CNF (ChainVariable n) :=
  [[(.inr 0, false)], [(.inr (Fin.last n), false)]] ++
    (List.finRange n).flatMap fun i =>
      xorRows (.inr i.castSucc) (.inl i) (.inr i.succ)

theorem parity3CNF_count (n : Nat) : (parity3CNF n).length = 4 * n + 2 := by
  simp [parity3CNF, xorRows, List.length_flatMap, Nat.add_comm, Nat.mul_comm]
  omega

theorem parity3CNF_width (n : Nat) :
    ∀ c ∈ parity3CNF n, c.length ≤ 3 := by
  intro c hc
  rcases List.mem_append.mp hc with base | blocks
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at base
    rcases base with rfl | rfl <;> simp
  · obtain ⟨i, _, clause⟩ := List.mem_flatMap.mp blocks
    simp only [xorRows, List.mem_cons, List.not_mem_nil, or_false] at clause
    rcases clause with rfl | rfl | rfl | rfl <;> simp

theorem parity3CNF_local {n : Nat} (x : Fin n → Bool) (y : Fin (n + 1) → Bool) :
    (parity3CNF n).eval (Sum.elim x y) = true ↔
      (y 0 = false ∧ y (Fin.last n) = false) ∧
        ∀ i : Fin n, y i.succ = Bool.xor (y i.castSucc) (x i) := by
  rw [parity3CNF, CNF.eval_append, Bool.and_eq_true_iff, CNF.eval_flatMap_eq_true_iff]
  simp [xorRows_exact]

private theorem asBit_xor (a b : Bool) : asBit (Bool.xor a b) = asBit a + asBit b := by
  cases a <;> cases b <;> decide

private theorem asBit_injective : Function.Injective asBit := by
  intro a b
  cases a <;> cases b <;> decide

private def prefixSum {n : Nat} (x : Fin n → Bool) (k : Nat) : F₂ :=
  ∑ i ∈ (univ : Finset (Fin n)).filter (fun i => i.val < k), asBit (x i)

private theorem prefix_zero {n : Nat} (x : Fin n → Bool) : prefixSum x 0 = 0 := by
  simp [prefixSum]

private theorem prefix_last {n : Nat} (x : Fin n → Bool) : prefixSum x n = paritySum x := by
  have all : (univ : Finset (Fin n)).filter (fun i => i.val < n) = univ := by
    ext i
    simp
  rw [prefixSum, all, paritySum]

private theorem prefix_step {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    prefixSum x (i.val + 1) = prefixSum x i.val + asBit (x i) := by
  let before := (univ : Finset (Fin n)).filter (fun j => j.val < i.val)
  have expanded : (univ : Finset (Fin n)).filter (fun j => j.val < i.val + 1) =
      insert i before := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, before]
    constructor
    · intro bound
      by_cases earlier : j.val < i.val
      · exact Or.inr earlier
      · exact Or.inl (Fin.ext (by omega))
    · rintro (rfl | early) <;> omega
  have absent : i ∉ before := by simp [before]
  simp only [prefixSum, expanded, before] at *
  rw [sum_insert absent, add_comm]

private theorem alignment {n : Nat} (x : Fin n → Bool) (y : Fin (n + 1) → Bool)
    (start : y 0 = false) (step : ∀ i : Fin n, y i.succ = Bool.xor (y i.castSucc) (x i))
    (j : Fin (n + 1)) : asBit (y j) = prefixSum x j.val := by
  have h : ∀ (k : Nat) (bound : k ≤ n),
      asBit (y ⟨k, Nat.lt_succ_of_le bound⟩) = prefixSum x k := by
    intro k
    induction k with
    | zero =>
      intro _
      change asBit (y 0) = _
      rw [start, prefix_zero]
      rfl
    | succ k ih =>
      intro bound
      let i : Fin n := ⟨k, by omega⟩
      change asBit (y i.succ) = prefixSum x (i.val + 1)
      have prior : asBit (y i.castSucc) = prefixSum x i.val := ih (by omega)
      rw [step, asBit_xor, prefix_step, prior]
  exact h j.val (Nat.le_of_lt_succ j.isLt)

def HasParityExtension {n : Nat} (x : Fin n → Bool) : Prop :=
  ∃ y : Fin (n + 1) → Bool, (parity3CNF n).eval (Sum.elim x y) = true

theorem parity3CNF_projection {n : Nat} (x : Fin n → Bool) :
    HasParityExtension x ↔ paritySum x = 0 := by
  constructor
  · rintro ⟨y, holds⟩
    obtain ⟨⟨start, finish⟩, steps⟩ := (parity3CNF_local x y).mp holds
    have endValue := alignment x y start steps (Fin.last n)
    change asBit (y (Fin.last n)) = prefixSum x n at endValue
    rw [finish, prefix_last] at endValue
    exact endValue.symm
  · intro even
    let y := fun j : Fin (n + 1) => decide (prefixSum x j.val = 1)
    have yValue : ∀ j, asBit (y j) = prefixSum x j.val := by
      intro j
      change asBit (decide (prefixSum x j.val = 1)) = prefixSum x j.val
      rcases bit_cases (prefixSum x j.val) with h | h <;> rw [h] <;> decide
    refine ⟨y, (parity3CNF_local x y).mpr ⟨⟨?_, ?_⟩, ?_⟩⟩
    · apply (asBit_eq_zero _).mp
      rw [yValue]
      exact prefix_zero x
    · apply (asBit_eq_zero _).mp
      rw [yValue]
      change prefixSum x n = 0
      rwa [prefix_last]
    · intro i
      apply asBit_injective
      rw [asBit_xor, yValue, yValue]
      exact prefix_step x i

theorem parity3CNF_rejection {n : Nat} (x : Fin n → Bool) :
    ¬ HasParityExtension x ↔ paritySum x = 1 := by
  rw [parity3CNF_projection]
  rcases bit_cases (paritySum x) with zero | one <;> simp_all

theorem parity3CNF_one_affine_row {n : Nat} (x : Fin n → Bool) :
    ¬ HasParityExtension x ↔ parityObservation (inputBits x) = 1 :=
  parity3CNF_rejection x

theorem parity3CNF_catalog_lower (n : Nat) {J : Type} [Fintype J]
    (catalog : J → Cube (Fin (n + 1)))
    (sound : ∀ j x, Matches (catalog j) x → ¬ HasParityExtension x)
    (cover : ∀ x, ¬ HasParityExtension x → ∃ j, Matches (catalog j) x) :
    2 ^ n ≤ Fintype.card J := by
  apply odd_catalog_lower n catalog
  · exact fun j x fits => (parity3CNF_rejection x).mp (sound j x fits)
  · exact fun x odd => cover x ((parity3CNF_rejection x).mpr odd)

end PolarityProjection

#print axioms PolarityProjection.parity3CNF_count
#print axioms PolarityProjection.parity3CNF_width
#print axioms PolarityProjection.parity3CNF_projection
#print axioms PolarityProjection.parity3CNF_one_affine_row
#print axioms PolarityProjection.parity3CNF_catalog_lower
