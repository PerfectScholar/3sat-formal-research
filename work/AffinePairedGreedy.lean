import AffinePairedCover
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A finite greedy cover for pairs of nonzero binary vectors.
For a fixed pair, exactly a quarter of all paired masks hit it. -/

namespace AffinePairedGreedy

open AffinePivotDefect AffinePairedCover Finset
open scoped BigOperators

private theorem quarter_step {A B : Type} [Fintype A] [Nonempty A]
    (hit : A → B → Prop) [DecidableRel hit] (todo : Finset B)
    (fraction : ∀ b ∈ todo, Fintype.card A ≤ 4 * (univ.filter fun a => hit a b).card) :
    ∃ a, todo.card ≤ 4 * (todo.filter (hit a)).card := by
  have count : (∑ a : A, (todo.filter (hit a)).card) =
      ∑ b ∈ todo, (univ.filter fun a => hit a b).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  by_contra absent
  have each (a : A) : 4 * (todo.filter (hit a)).card < todo.card :=
    Nat.lt_of_not_ge fun sufficient => absent ⟨a, sufficient⟩
  have low : (∑ a : A, 4 * (todo.filter (hit a)).card) < ∑ _a : A, todo.card :=
    Finset.sum_lt_sum_of_nonempty univ_nonempty fun a _ => each a
  have high : (∑ _a : A, todo.card) ≤ ∑ a : A, 4 * (todo.filter (hit a)).card := by
    calc
      _ = ∑ _b ∈ todo, Fintype.card A := by simp [Nat.mul_comm]
      _ ≤ ∑ b ∈ todo, 4 * (univ.filter fun a => hit a b).card :=
        Finset.sum_le_sum fraction
      _ = _ := by simp only [← Finset.mul_sum, count]
  exact (not_lt_of_ge high) low

private theorem greedy_budget {A B : Type} [Fintype A] [Nonempty A]
    (hit : A → B → Prop) [DecidableRel hit] (todo : Finset B)
    (fraction : ∀ b ∈ todo, Fintype.card A ≤ 4 * (univ.filter fun a => hit a b).card)
    (steps : Nat) :
    ∃ (checks : List A) (remaining : Finset B), checks.length = steps ∧
      (∀ b ∈ todo, (∃ a ∈ checks, hit a b) ∨ b ∈ remaining) ∧
      4 ^ steps * remaining.card ≤ 3 ^ steps * todo.card := by
  induction steps generalizing todo with
  | zero => exact ⟨[], todo, rfl, fun _ h => Or.inr h, by simp⟩
  | succ steps ih =>
    obtain ⟨chosen, hits⟩ := quarter_step hit todo fraction
    let next := todo.filter fun b => ¬ hit chosen b
    have decrease : 4 * next.card ≤ 3 * todo.card := by
      have partition := card_filter_add_card_filter_not (s := todo) (hit chosen)
      change (todo.filter (hit chosen)).card + next.card = todo.card at partition
      omega
    obtain ⟨checks, remain, count, covered, bound⟩ :=
      ih next (fun b hb => fraction b (mem_filter.mp hb).1)
    refine ⟨chosen :: checks, remain, by simp [count], ?_, ?_⟩
    · intro b belongs
      by_cases current : hit chosen b
      · exact Or.inl ⟨chosen, List.mem_cons_self, current⟩
      · rcases covered b (mem_filter.mpr ⟨belongs, current⟩) with
          ⟨someCheck, used, reaches⟩ | left
        · exact Or.inl ⟨someCheck, List.mem_cons_of_mem _ used, reaches⟩
        · exact Or.inr left
    · calc
        4 ^ (steps + 1) * remain.card = 4 * (4 ^ steps * remain.card) := by rw [pow_succ]; ac_rfl
        _ ≤ 4 * (3 ^ steps * next.card) := Nat.mul_le_mul_left _ bound
        _ = 3 ^ steps * (4 * next.card) := by ac_rfl
        _ ≤ 3 ^ steps * (3 * todo.card) := Nat.mul_le_mul_left _ decrease
        _ = 3 ^ (steps + 1) * todo.card := by rw [pow_succ, Nat.mul_assoc]

private theorem dot_add_mask {n : Nat} (a b x : Word n) :
    dot (a + b) x = dot a x + dot b x := by
  simp [dot, add_mul, sum_add_distrib]

private theorem one_mask {n : Nat} (x : Word n) (nonzero : x ≠ 0) :
    ∃ mask : Word n, dot mask x = 1 := by
  have loc : ∃ i, x i ≠ 0 := by
    by_contra! vanishes
    exact nonzero (funext vanishes)
  obtain ⟨i, hasBit⟩ := loc
  have bit := (bit_cases (x i)).resolve_left hasBit
  refine ⟨Pi.single i 1, ?_⟩
  unfold dot
  rw [sum_eq_single i]
  · simp [bit]
  · intro j _ different
    simp [Pi.single_eq_of_ne different]
  · simp

private theorem half_hit {n : Nat} (x : Word n) (nonzero : x ≠ 0) :
    2 * (univ.filter fun mask : Word n => dot mask x = 1).card = Fintype.card (Word n) := by
  obtain ⟨shift, one⟩ := one_mask x nonzero
  have balanced :
      (univ.filter fun mask : Word n => dot mask x = 1).card =
      (univ.filter fun mask : Word n => ¬ dot mask x = 1).card := by
    apply card_bijective (fun mask => mask + shift) (Equiv.addRight shift).bijective
    intro mask
    simp only [mem_filter, mem_univ, true_and, dot_add_mask, one]
    rcases bit_cases (dot mask x) with bit | bit <;> rw [bit] <;> decide
  have splitCount := card_filter_add_card_filter_not (s := (univ : Finset (Word n)))
    (fun mask => dot mask x = 1)
  rw [← balanced, card_univ] at splitCount
  omega

def maskHits {r s : Nat} (m p : TestPair r s) : Prop := dot m.1 p.1 = 1 ∧ dot m.2 p.2 = 1

instance {r s : Nat} : DecidableRel (maskHits (r := r) (s := s)) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

private theorem quarter_hits {r s : Nat} (p : TestPair r s) (left : p.1 ≠ 0) (right : p.2 ≠ 0) :
    4 * (univ.filter fun m => maskHits m p).card = Fintype.card (TestPair r s) := by
  have splitProduct :
      (univ.filter fun m => maskHits m p) =
      (univ.filter fun m : Word r => dot m p.1 = 1) ×ˢ
      (univ.filter fun m : Word s => dot m p.2 = 1) := by
    apply Finset.ext
    intro m
    constructor
    · intro member
      have hit := (mem_filter.mp member).2
      exact mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, hit.1⟩, mem_filter.mpr ⟨mem_univ _, hit.2⟩⟩
    · intro pair
      obtain ⟨leftMask, rightMask⟩ := mem_product.mp pair
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp leftMask).2, (mem_filter.mp rightMask).2⟩
  rw [splitProduct, card_product, Fintype.card_prod]
  calc
    _ = (2 * (univ.filter fun m : Word r => dot m p.1 = 1).card) *
        (2 * (univ.filter fun m : Word s => dot m p.2 = 1).card) := by
          ring
    _ = _ := by rw [half_hit p.1 left, half_hit p.2 right]

/-- At most five pairs of linear tests per field bit suffice for the inner
    cover. The algorithm greedily removes at least one quarter per round. -/
theorem inner_pairs (d : Nat) : ∃ tests : List (TestPair d d),
    tests.length ≤ 5 * d ∧ CoversPairs tests := by
  by_cases positive : d = 0
  · subst d
    refine ⟨[], by simp, fun x _ hx _ => ?_⟩
    exact False.elim (hx (funext fun i => Fin.elim0 i))
  let todo : Finset (TestPair d d) := univ.filter fun p => p.1 ≠ 0 ∧ p.2 ≠ 0
  obtain ⟨checks, rest, count, covered, bound⟩ :=
    greedy_budget maskHits todo (fun p hp => by
      have nz := (mem_filter.mp hp).2
      exact (quarter_hits p nz.1 nz.2).ge) (5 * d)
  have target_size : todo.card ≤ 4 ^ d := by
    calc
      todo.card ≤ Fintype.card (TestPair d d) := card_le_univ _
      _ = 4 ^ d := by
        simp [Fintype.card_prod, ZMod.card, ← Nat.mul_pow]
  have degree_bound : 3 ^ (5 * d) * 4 ^ d < 4 ^ (5 * d) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_lt_pow_left (by decide) positive
  have empty : rest = ∅ := by
    apply card_eq_zero.mp
    by_contra nonempty
    have pos : 1 ≤ rest.card := by omega
    have chain := calc
      4 ^ (5 * d) = 4 ^ (5 * d) * 1 := by simp
      _ ≤ 4 ^ (5 * d) * rest.card := Nat.mul_le_mul_left _ pos
      _ ≤ 3 ^ (5 * d) * todo.card := bound
      _ ≤ 3 ^ (5 * d) * 4 ^ d := Nat.mul_le_mul_left _ target_size
    exact (not_lt_of_ge chain) degree_bound
  refine ⟨checks, count.le, fun x y hx hy => ?_⟩
  have present : (x, y) ∈ todo := mem_filter.mpr ⟨mem_univ _, hx, hy⟩
  rcases covered (x, y) present with reached | no
  · exact reached
  · simp [empty] at no

end AffinePairedGreedy

#print axioms AffinePairedGreedy.inner_pairs
