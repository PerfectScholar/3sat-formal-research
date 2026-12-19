import AffineConditionalHittingBias
import CslibFrontier.Foundations.Data.BitString.ZModTwo

/-! Read affine forms of finite field coordinates as parities of bits. -/
namespace BooleanWitnessAlgebra.Conditional

open AffinePivotDefect Cslib Cslib.BitString Cslib.Probability Finset
open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I]

def supportOf (a : I → Bool) : Finset I := Finset.univ.filter fun i => a i

private theorem supportOf_decide (s : Finset I) : supportOf (fun i => decide (i ∈ s)) = s := by
  ext i
  simp [supportOf]

private theorem bitVector_support (a : I → Bool) (i : I) :
    bitVector (supportOf a) i = bitEquiv.symm (a i) := by
  cases h : a i <;> simp [supportOf,bitVector,h]

def coefficients (q : Form I) : I → Bool :=
  fun i => bitEquiv (q.linear (Pi.single i 1))

private theorem linear_is_parity (q : Form I) (a : I → Bool) :
    q.linear (bitVector (supportOf a)) = bitEquiv.symm (coefficients q ⬝ᵥ a) := by
  have decomposition :
      (∑ i : I, bitEquiv.symm (a i) • (Pi.single i (1 : F₂) : Point I)) =
        bitVector (supportOf a) := by
    funext j
    rw [Finset.sum_apply,bitVector_support]
    simp [Pi.single_apply]
  calc
    _ = ∑ i : I, q.linear (bitEquiv.symm (a i) • Pi.single i 1) := by rw [← decomposition,map_sum]
    _ = _ := by
      rw [dotProduct,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul]
      simp [coefficients,smul_eq_mul,mul_comm]

theorem affine_of_equal_parity (q : Form I) {a w : I → Bool}
    (same : coefficients q ⬝ᵥ w = coefficients q ⬝ᵥ a) :
    q (bitVector (supportOf w)) = q (bitVector (supportOf a)) := by
  have read (x : I → Bool) : q (bitVector (supportOf x)) =
      q.linear (bitVector (supportOf x)) + q 0 := by
    have applyAt := q.map_vadd (0 : Point I) (bitVector (supportOf x))
    change q (bitVector (supportOf x) + 0) = _ at applyAt
    rwa [add_zero] at applyAt
  rw [read w,read a,linear_is_parity,linear_is_parity,same]

theorem bias_hits_affine {X : PMF (I → Bool)} {ε : ℝ} (small : IsSmallBias ε X)
    (nonneg : 0 ≤ ε) {r : Nat} (budget : ((2 : ℝ)^r - 1) * ε < 1) :
    Hits r (supportOf '' X.support) Set.univ := by
  intro tests bounded hasPoint
  obtain ⟨s,_,valid⟩ := hasPoint
  let a : I → Bool := fun i => decide (i ∈ s)
  let rows : Fin tests.length → I → Bool := fun i => coefficients tests[i]
  have chooseLess : ((2 : ℝ)^Fintype.card (Fin tests.length) - 1) * ε < 1 := by
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (sub_le_sub_right (pow_le_pow_right₀ (by norm_num) bounded) _) nonneg) budget
  obtain ⟨w,hw,read⟩ := parity_fibre_hit small nonneg chooseLess rows a
  have atPoint : supportOf a = s := supportOf_decide s
  refine ⟨supportOf w,⟨w,hw,rfl⟩,?_⟩
  intro f present
  obtain ⟨i,used,rfl⟩ := List.mem_iff_getElem.mp present
  have eq := affine_of_equal_parity tests[i] (congrFun read ⟨i,used⟩)
  rw [eq,atPoint]
  exact valid tests[i] (List.getElem_mem used)

end BooleanWitnessAlgebra.Conditional
