import AffineConditionalHitting
import CslibFrontier.Probability.SmallBias
import Mathlib.Tactic.Linarith

/-! Small bias hits every consistent parity fibre, including dependent equations. -/
namespace BooleanWitnessAlgebra.Conditional

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped BigOperators

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def parityReads (rows : J → I → Bool) (a : I → Bool) : J → Bool :=
  fun j => rows j ⬝ᵥ a

/-- Dependences in the requested equations contribute (+1) at a feasible right-hand side. -/
theorem parity_fibre_hit {X : PMF (I → Bool)} {ε : ℝ} (small : IsSmallBias ε X)
    (nonneg : 0 ≤ ε) (budget : ((2 : ℝ) ^ Fintype.card J - 1) * ε < 1)
    (rows : J → I → Bool) (a : I → Bool) :
    ∃ w ∈ X.support, parityReads rows w = parityReads rows a := by
  classical
  let z := parityReads rows a
  let Y := X.map (parityReads rows)
  have contribution (S : Finset J) (nonempty : S.Nonempty) :
      -ε ≤ bias Y S * chi ℝ S z := by
    let coeff : I → Bool := ∑ j ∈ S, rows j
    have estimate : bias Y S = bias X {i | coeff i} := by
      exact bias_map_dotProduct X rows S
    have atTarget : chi ℝ S z = chi ℝ {i | coeff i} a := by
      rw [chi_eq_signVal_parityOn,parityOn_eq_sum]
      change signVal (∑ j ∈ S, rows j ⬝ᵥ a) = _
      rw [← sum_dotProduct,signVal_dotProduct]
    by_cases zero : coeff = 0
    · have empty : ({i | coeff i} : Finset I) = ∅ := by simp [zero]
      rw [estimate,atTarget,empty]
      simp
      linarith
    · have has : ({i | coeff i} : Finset I).Nonempty := by
        obtain ⟨i,nonzero⟩ := Function.ne_iff.mp zero
        exact ⟨i,mem_filter.mpr ⟨mem_univ _,Bool.eq_true_of_not_eq_false nonzero⟩⟩
      have bounded : |bias Y S * chi ℝ S z| ≤ ε := by
        rw [abs_mul,abs_chi,mul_one,estimate]
        exact small _ has
      exact (abs_le.mp bounded).1
  have rest : -(2 ^ Fintype.card J - 1) * ε ≤
      ∑ S : Finset J with S.Nonempty, bias Y S * chi ℝ S z := by
    have bound := sum_le_sum (s := (univ : Finset (Finset J)).filter Finset.Nonempty)
      (fun S used => contribution S (mem_filter.mp used).2)
    have left : (∑ S : Finset J with S.Nonempty, (-ε)) = -(2 ^ Fintype.card J - 1) * ε := by
      rw [sum_const,nsmul_eq_mul]
      rw [card_filter_nonempty]
      ring
    rwa [left] at bound
  have empty : (∑ S : Finset J with ¬ S.Nonempty, bias Y S * chi ℝ S z) = 1 := by
    rw [sum_eq_single_of_mem ∅ (by simp)]
    · simp
    · intro S used diff
      exact False.elim ((mem_filter.mp used).2 (Finset.nonempty_iff_ne_empty.mpr diff))
  have total := sum_filter_add_sum_filter_not (univ : Finset (Finset J)) Finset.Nonempty
    (fun S => bias Y S * chi ℝ S z)
  have inversion := sum_fourierCoeff_mul_chi (fun x => (Y x).toReal) z
  simp only [fourierCoeff_eq_sum,div_mul_eq_mul_div,← sum_div] at inversion
  change (∑ S, bias Y S * chi ℝ S z) / 2 ^ Fintype.card J = (Y z).toReal at inversion
  have mass := ((div_eq_iff (by positivity : (2 : ℝ)^Fintype.card J ≠ 0)).mp inversion).trans
    (mul_comm _ _)
  rw [empty,mass] at total
  have supported : z ∈ Y.support := by
    by_contra no
    rw [(Y.apply_eq_zero_iff z).mpr no,ENNReal.toReal_zero,mul_zero] at total
    linarith
  exact (PMF.mem_support_map_iff (parityReads rows) X z).mp supported

end BooleanWitnessAlgebra.Conditional
