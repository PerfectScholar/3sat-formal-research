import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Short integer cutoffs that distinguish the model counts of switched CNF
    residuals, even after multiplying counts by arbitrary powers of two. -/

namespace ResidualCountMarkers

open scoped BigOperators

def base (n : Nat) : Nat := 2 * n.factorial

def marker {n : Nat} (i : Fin n) : Nat := 1 + (i.val + 1) * base n

theorem marker_gt_one {n : Nat} (i : Fin n) : 1 < marker i := by
  have positive : 0 < base n := Nat.mul_pos (by decide) (Nat.factorial_pos n)
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos _) positive)

theorem coprime_base {n : Nat} (i : Fin n) : Nat.Coprime (marker i) (base n) := by
  exact (Nat.coprime_add_mul_right_left 1 (base n) (i.val + 1)).mpr (Nat.coprime_one_left _)

theorem coprime_two {n : Nat} (i : Fin n) : Nat.Coprime (marker i) 2 :=
  (coprime_base i).of_dvd_right ⟨n.factorial, rfl⟩

private theorem coprime_of_lt {n : Nat} {i j : Fin n} (lt : i.val < j.val) :
    Nat.Coprime (marker i) (marker j) := by
  have dvd : j.val - i.val ∣ base n := by
    exact (Nat.dvd_factorial (by omega) (by omega)).trans (Nat.dvd_mul_left _ _)
  have diff : marker j = (j.val - i.val) * base n + marker i := by
    have split : j.val + 1 = (j.val - i.val) + (i.val + 1) := by omega
    unfold marker
    rw [split, Nat.add_mul]
    ac_rfl
  rw [diff, Nat.coprime_add_self_right]
  exact ((coprime_base i).of_dvd_right dvd).mul_right (coprime_base i)

theorem coprime_distinct {n : Nat} {i j : Fin n} (ne : i ≠ j) :
    Nat.Coprime (marker i) (marker j) := by
  rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
  · exact coprime_of_lt lt
  · exact False.elim (ne (Fin.ext eq))
  · exact (coprime_of_lt gt).symm

def lowBits {n : Nat} (i : Fin n) : Nat := (marker i).log2

theorem low_le_marker {n : Nat} (i : Fin n) : 2 ^ lowBits i ≤ marker i :=
  Nat.log2_self_le (by have := marker_gt_one i; omega)

theorem marker_lt_top {n : Nat} (i : Fin n) : marker i < 2 ^ (lowBits i + 1) :=
  Nat.lt_log2_self

theorem lowBits_bound {n : Nat} (i : Fin n) : lowBits i ≤ n * n + n + 2 := by
  have fac : n.factorial ≤ 2 ^ (n * n) := by
    rw [Nat.pow_mul]
    exact (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _)
  have factor : i.val + 1 ≤ 2 ^ n := Nat.le_trans (by omega) (Nat.le_of_lt Nat.lt_two_pow_self)
  have product : (i.val + 1) * base n ≤ 2 ^ n * (2 * 2 ^ (n * n)) :=
    Nat.mul_le_mul factor (Nat.mul_le_mul_left 2 fac)
  have positive : 0 < (i.val + 1) * base n :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (by decide) (Nat.factorial_pos _))
  have upper : marker i ≤ 2 ^ (n * n + n + 2) := calc
    marker i ≤ 2 * ((i.val + 1) * base n) := by unfold marker; omega
    _ ≤ 2 * (2 ^ n * (2 * 2 ^ (n * n))) := Nat.mul_le_mul_left 2 product
    _ = 2 ^ (n * n + n + 2) := by
      rw [Nat.pow_add, Nat.pow_add]
      simp only [show 2 ^ 2 = 2 * 2 by decide]
      ac_rfl
  have small : marker i < 2 ^ (n * n + n + 2 + 1) :=
    Nat.lt_of_le_of_lt upper (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  exact Nat.le_of_lt_succ ((Nat.log2_lt (by have := marker_gt_one i; omega)).mpr small)

def limit {n : Nat} (switch : Fin n → Bool) (i : Fin n) : Nat :=
  if switch i then marker i else 2 ^ lowBits i

def count {n : Nat} (switch : Fin n → Bool) : Nat := 2 * ∏ i, limit switch i

theorem count_signature {n : Nat} (switch : Fin n → Bool) (i : Fin n) (shift : Nat) :
    marker i ∣ 2 ^ shift * count switch ↔ switch i = true := by
  cases value : switch i with
  | false =>
    simp only [Bool.false_eq_true, iff_false]
    intro divides
    have each : ∀ j : Fin n, Nat.Coprime (marker i) (limit switch j) := by
      intro j
      unfold limit
      cases choice : switch j
      · simpa [choice] using (coprime_two i).pow_right (lowBits j)
      · have distinct : i ≠ j := fun eq => by subst j; rw [value] at choice; contradiction
        simpa [choice] using coprime_distinct distinct
    have coprime : Nat.Coprime (marker i) (2 ^ shift * count switch) :=
      ((coprime_two i).pow_right shift).mul_right
        ((coprime_two i).mul_right (Nat.coprime_fintype_prod_right_iff.mpr each))
    have large := marker_gt_one i
    have eq := coprime.eq_one_of_dvd divides
    omega
  | true =>
    simp only [iff_true]
    have selected : marker i ∣ ∏ j, limit switch j := by
      have here : limit switch i = marker i := by simp [limit, value]
      exact here ▸ Finset.dvd_prod_of_mem (limit switch) (Finset.mem_univ i)
    unfold count
    exact (selected.trans (Nat.dvd_mul_left _ _)).trans (Nat.dvd_mul_left _ _)

theorem counts_separate_with_free_bits {n : Nat} {left right : Fin n → Bool}
    {a b : Nat} (same : 2 ^ a * count left = 2 ^ b * count right) : left = right := by
  funext i
  have equivalence := (count_signature left i a).symm.trans
    ((show marker i ∣ 2 ^ a * count left ↔ marker i ∣ 2 ^ b * count right by rw [same]).trans
      (count_signature right i b))
  cases l : left i <;> cases r : right i <;> simp [l, r] at equivalence ⊢

end ResidualCountMarkers

#print axioms ResidualCountMarkers.lowBits_bound
#print axioms ResidualCountMarkers.count_signature
#print axioms ResidualCountMarkers.counts_separate_with_free_bits
