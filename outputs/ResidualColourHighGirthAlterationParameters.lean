import ResidualColourHighGirthAlteration
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Cast

namespace CanonicalResidual.HighGirthAlteration

open MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators

noncomputable section

set_option maxRecDepth 13000
set_option maxHeartbeats 550000

private def population (t : Nat) : Nat := t^44
private def independentLimit (t : Nat) : Nat := 4*t^43

private def edgeProbability (t : Nat) (large : 4 ≤ t) : I :=
  ⟨1/(t : ℝ)^42,by
    have bound : (4 : ℝ) ≤ t := by exact_mod_cast large
    have unit : (1 : ℝ) ≤ t := by linarith
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (one_le_pow₀ unit)⟩⟩

private theorem cycle_bound (t : Nat) (large : 4 ≤ t) :
    (∑ i : Fin 18, ((population t : ℝ)*(edgeProbability t large : ℝ)) ^ cycleSize i) <
      (population t : ℝ)/8 := by
  have bound : (4 : ℝ) ≤ t := by exact_mod_cast large
  have unit : (1 : ℝ) ≤ t := by linarith
  have base : (population t : ℝ)*(edgeProbability t large : ℝ) = (t : ℝ)^2 := by
    simp only [population,Nat.cast_pow,edgeProbability]
    have positive : (0 : ℝ) < t := by linarith
    have cancel : ((t : ℝ)^42) * (1/(t : ℝ)^42) = 1 := by
      rw [mul_comm,one_div_mul_cancel (pow_ne_zero _ positive.ne')]
    rw [show (44 : Nat) = 2+42 by decide,pow_add,mul_assoc,cancel,mul_one]
  rw [base]
  have oneSquare : (1 : ℝ) ≤ (t : ℝ)^2 := one_le_pow₀ unit
  calc
    (∑ i : Fin 18, ((t : ℝ)^2)^cycleSize i) ≤ ∑ _ : Fin 18, ((t : ℝ)^2)^20 := by
      apply Finset.sum_le_sum
      intro i _
      exact pow_le_pow_right₀ oneSquare (by have := i.isLt; unfold cycleSize; omega)
    _ = (18 : ℝ)*(t : ℝ)^40 := by simp [← pow_mul]
    _ < (population t : ℝ)/8 := by
      have cap : (4 : ℝ)^4 ≤ (t : ℝ)^4 := pow_le_pow_left₀ (by norm_num) bound _
      have margin : 0 < (t : ℝ)^4-144 := by linarith
      have strict := mul_pos (show 0 < (t : ℝ)^40 by positivity) margin
      rw [population,Nat.cast_pow,show (44 : Nat) = 40+4 by decide,pow_add]
      nlinarith

private theorem exponential_independent_bound {n k : Nat} {p : I}
    (large : 3 ≤ n) (dense : 2*(n : ℝ) ≤ (p : ℝ)*(k.choose 2 : ℝ)) :
    (2 : ℝ)^n * (1-(p : ℝ)) ^ k.choose 2 < 1/4 := by
  have expOne : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have countBound : (2 : ℝ)^n ≤ Real.exp (n : ℝ) := by
    calc
      (2 : ℝ)^n ≤ (Real.exp 1)^n := pow_le_pow_left₀ (by norm_num) expOne _
      _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have miss : 0 ≤ 1-(p : ℝ) := sub_nonneg.mpr p.property.2
  have powerBound : (1-(p : ℝ)) ^ k.choose 2 ≤ Real.exp (-(p : ℝ)*(k.choose 2 : ℝ)) := by
    calc
      (1-(p : ℝ)) ^ k.choose 2 ≤ (Real.exp (-(p : ℝ))) ^ k.choose 2 :=
        pow_le_pow_left₀ miss (Real.one_sub_le_exp_neg _) _
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  have nLarge : (3 : ℝ) ≤ n := by exact_mod_cast large
  calc
    (2 : ℝ)^n * (1-(p : ℝ)) ^ k.choose 2 ≤ Real.exp (n : ℝ) * Real.exp (-(p : ℝ)*(k.choose 2 : ℝ)) :=
      mul_le_mul countBound powerBound (pow_nonneg miss _) (Real.exp_nonneg _)
    _ ≤ Real.exp (-3) := by rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
    _ ≤ (1/8 : ℝ) := by
      rw [Real.exp_neg]
      have cube : (8 : ℝ) ≤ Real.exp 3 := by
        calc
          (8 : ℝ) = 2^3 := by norm_num
          _ ≤ (Real.exp 1)^3 := pow_le_pow_left₀ (by norm_num) expOne _
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      simpa [one_div] using (one_div_le_one_div_of_le (show (0 : ℝ) < 8 by norm_num) cube)
    _ < 1/4 := by norm_num

private theorem independent_bound (t : Nat) (large : 4 ≤ t) :
    (2 : ℝ)^population t * (1-(edgeProbability t large : ℝ)) ^ (independentLimit t).choose 2 < 1/4 := by
  have unit : 1 ≤ t := by omega
  have tPos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have nLarge : 3 ≤ population t := by
    exact (by omega : 3 ≤ t).trans (Nat.le_self_pow (by decide : (44 : Nat) ≠ 0) t)
  apply exponential_independent_bound nLarge
  have kLarge : (2 : ℝ) ≤ (independentLimit t : ℝ) := by
    have powUnit : (1 : ℝ) ≤ (t : ℝ)^43 := one_le_pow₀ (by exact_mod_cast unit)
    simp only [independentLimit,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    linarith
  have pairLower : (independentLimit t : ℝ)^2/4 ≤ ((independentLimit t).choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ independentLimit t by positivity) (show (0 : ℝ) ≤ independentLimit t-2 by linarith)]
  have form : (edgeProbability t large : ℝ) * ((independentLimit t : ℝ)^2/4) =
      4*(population t : ℝ) := by
    simp only [edgeProbability,independentLimit,population,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    have squares : (4*(t : ℝ)^43)^2/4 = 4*(t : ℝ)^86 := by
      rw [mul_pow,← pow_mul]
      ring
    rw [squares,show (86 : Nat) = 44+42 by decide,pow_add]
    calc
      _ = (4*(t : ℝ)^44) * ((1/(t : ℝ)^42)*(t : ℝ)^42) := by ring
      _ = _ := by rw [one_div_mul_cancel (pow_ne_zero _ tPos.ne'),mul_one]
  calc
    2*(population t : ℝ) ≤ 4*(population t : ℝ) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (edgeProbability t large : ℝ) * ((independentLimit t : ℝ)^2/4) := form.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left pairLower (edgeProbability t large).property.1

private theorem exists_at_parameters {q t : Nat} (large : 4 ≤ t) (bound : 8*q ≤ t) :
    ∃ G : SimpleGraph (Fin (population t)),
      q*independentLimit t < (remaining G).card ∧ ¬ hasLargeIndependent G (independentLimit t) ∧
      ∀ x (w : (G.induce (↑(remaining G) : Set (Fin (population t)))).Walk x x), w.IsCycle → 20 < w.length := by
  have tPos : 0 < t := (by decide : 0 < 4).trans_le large
  have pos : 0 < population t := Nat.pow_pos tPos
  obtain ⟨G,few,independent⟩ := sample_with_few_short_cycles (population t) (independentLimit t)
    (edgeProbability t large) pos (cycle_bound t large) (independent_bound t large)
  have enough : population t < 2*(remaining G).card := remaining_large few
  have budget : 2*(q*independentLimit t) ≤ population t := by
    calc
      2*(q*independentLimit t) = (8*q)*t^43 := by unfold independentLimit; ring
      _ ≤ t*t^43 := Nat.mul_le_mul_right _ bound
      _ = population t := by
        change t*t^43 = t^44
        exact (Nat.mul_comm _ _).trans (pow_succ t 43).symm
  have size : q*independentLimit t < (remaining G).card :=
    Nat.lt_of_mul_lt_mul_left (budget.trans_lt enough)
  exact ⟨G,size,independent,remaining_long_cycles G⟩

theorem exists_long_cycles_with_small_independent_sets (q : Nat) :
    ∃ (n k : Nat) (G : SimpleGraph (Fin n)),
      q*k < (remaining G).card ∧ ¬ hasLargeIndependent G k ∧
      ∀ x (w : (G.induce (↑(remaining G) : Set (Fin n))).Walk x x), w.IsCycle → 20 < w.length := by
  let t := 16*(q+1)
  have large : 4 ≤ t := by dsimp [t]; omega
  have bound : 8*q ≤ t := by dsimp [t]; omega
  exact ⟨population t,independentLimit t,exists_at_parameters large bound⟩

end

end CanonicalResidual.HighGirthAlteration
