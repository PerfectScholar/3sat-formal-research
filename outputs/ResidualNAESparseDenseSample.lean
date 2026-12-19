import ResidualNAESparseColorSample
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The expected number of small dense configurations is independent of the vertex count. -/
namespace CanonicalResidual.NAE.SparseConstruction

open FiniteAverage
open scoped BigOperators
open Finset

abbrev DenseEvent (n m : Nat) := Σ _ : Nat, Finset (Fin m) × Finset (Fin n)

def eventSpace (n m cap : Nat) : Finset (DenseEvent n m) :=
  (range cap).sigma (fun j =>
    ((univ : Finset (Fin m)).powersetCard (j+1)) ×ˢ ((univ : Finset (Fin n)).powersetCard (2*(j+1))))

abbrev Inside {n : Nat} (u : Finset (Fin n)) (t : Triple n) : Prop :=
  t.1 ∈ u ∧ t.2.1 ∈ u ∧ t.2.2 ∈ u

def Realized {n m : Nat} (f : Sample n m) (e : DenseEvent n m) : Prop :=
  ∀ i ∈ e.2.1, Inside e.2.2 (f i)

noncomputable def badEvents {n m : Nat} (cap : Nat) (f : Sample n m) : Finset (DenseEvent n m) := by
  classical
  exact (eventSpace n m cap).filter (Realized f)

theorem mem_badEvents {n m cap : Nat} {f : Sample n m} {j : Nat}
    {i : Finset (Fin m)} {u : Finset (Fin n)} :
    ⟨j,(i,u)⟩ ∈ badEvents cap f ↔
      j < cap ∧ i.card = j+1 ∧ u.card = 2*(j+1) ∧ ∀ v ∈ i, Inside u (f v) := by
  classical
  simp only [badEvents,mem_filter,eventSpace,Finset.mem_sigma,mem_range,mem_product,
    mem_powersetCard,subset_univ,true_and,Realized]
  tauto

private theorem avg_realized {n m : Nat} (positive : 0 < n) (e : DenseEvent n m) :
    avg (fun f : Sample n m => indicator (Realized f e)) =
      (((e.2.2.card : ℚ)^3) / (n : ℚ)^3)^e.2.1.card := by
  classical
  have h : Nonempty (Triple n) := Fintype.card_pos_iff.mp (by rw [card_triple]; positivity)
  have sets : (univ.filter (Inside e.2.2) : Finset (Triple n)) = e.2.2 ×ˢ (e.2.2 ×ˢ e.2.2) := by
    ext ⟨x,y,z⟩
    simp [Inside]
  rw [show (fun f : Sample n m => indicator (Realized f e)) =
    (fun f : Sample n m => indicator (∀ i ∈ e.2.1, Inside e.2.2 (f i))) from rfl,
    avg_cylinder,sets,card_product,card_product,card_triple,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  simp [pow_succ,mul_assoc]

def momentBound (cap : Nat) : ℚ :=
  ∑ j ∈ range cap, ((1728 : ℚ) * (((2*(j+1) : Nat) : ℚ)^3))^(j+1)

theorem momentBound_nonneg (cap : Nat) : 0 ≤ momentBound cap := by
  apply Finset.sum_nonneg
  intro j _
  positivity

theorem avg_badEvents {n : Nat} (positive : 0 < n) (cap : Nat) :
    avg (fun f : Sample n (trials n) => ((badEvents cap f).card : ℚ)) ≤ momentBound cap := by
  classical
  have eq (f : Sample n (trials n)) : ((badEvents cap f).card : ℚ) =
      ∑ e ∈ eventSpace n (trials n) cap, indicator (Realized f e) :=
    (sum_indicator (eventSpace n (trials n) cap) (Realized f)).symm
  simp_rw [eq]
  rw [avg_sum]
  simp_rw [avg_realized positive]
  rw [eventSpace,Finset.sum_sigma]
  apply Finset.sum_le_sum
  intro j _
  let r := j+1
  let slots := (univ : Finset (Fin (trials n))).powersetCard r
  let sets := (univ : Finset (Fin n)).powersetCard (2*r)
  have each (e : Finset (Fin (trials n)) × Finset (Fin n)) (he : e ∈ slots ×ˢ sets) :
      (((e.2.card : ℚ)^3) / (n : ℚ)^3)^e.1.card =
        ((((2*r : Nat) : ℚ)^3) / (n : ℚ)^3)^r := by
    have first := (mem_powersetCard.mp (mem_product.mp he).1).2
    have second := (mem_powersetCard.mp (mem_product.mp he).2).2
    rw [first,second]
  change (∑ e ∈ slots ×ˢ sets, (((e.2.card : ℚ)^3) / (n : ℚ)^3)^e.1.card) ≤
    ((1728 : ℚ) * ((2*r : Nat) : ℚ)^3)^r
  rw [Finset.sum_congr rfl each,Finset.sum_const,nsmul_eq_mul,Finset.card_product,
    Nat.cast_mul]
  let P : ℚ := ((((2*r : Nat) : ℚ)^3) / (n : ℚ)^3)^r
  have first : (slots.card : ℚ) ≤ ((1728 : ℚ)*(n : ℚ))^r := by
    rw [show slots.card = (trials n).choose r by simp [slots],
      show trials n = 1728*n by unfold trials; omega]
    exact_mod_cast Nat.choose_le_pow (1728*n) r
  have second : (sets.card : ℚ) ≤ (n : ℚ)^(2*r) := by
    rw [show sets.card = n.choose (2*r) by simp [sets]]
    exact_mod_cast Nat.choose_le_pow n (2*r)
  have bounded := mul_le_mul first second (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right bounded (show 0 ≤ P by dsimp [P]; positivity)).trans_eq ?_
  change ((1728 : ℚ)*(n : ℚ))^r * (n : ℚ)^(2*r) *
    ((((2*r : Nat) : ℚ)^3) / (n : ℚ)^3)^r =
      ((1728 : ℚ) * ((2*r : Nat) : ℚ)^3)^r
  rw [pow_mul (n : ℚ) 2 r,← mul_pow,← mul_pow]
  congr 1
  have hz : (n : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt positive
  field_simp [hz]

end CanonicalResidual.NAE.SparseConstruction
