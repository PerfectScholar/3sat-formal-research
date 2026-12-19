import ResidualNAEQuadraticCliqueSymmetricPairModel
import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
import CslibFrontier.Foundations.Data.BitString.ZModSpace

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Schur

open scoped Matrix
open Matrix

set_option maxHeartbeats 1850000

def form {ι : Type} [Fintype ι] (A : Matrix ι ι ℚ) (x : ι → ℚ) : ℚ :=
  x ⬝ᵥ (A *ᵥ x)

def Nonnegative {ι : Type} [Fintype ι] (A : Matrix ι ι ℚ) : Prop :=
  ∀ x, 0 ≤ form A x

def extended {ι : Type} [Fintype ι] (A : Matrix ι ι ℚ) (b : ι → ℚ) (d t : ℚ)
    (z : ι → ℚ) : ℚ :=
  d*t^2 + 2*t*(b ⬝ᵥ z) + form A z

private theorem cross_symm {ι : Type} [Fintype ι] {A : Matrix ι ι ℚ} (symmetric : Aᵀ = A)
    (u v : ι → ℚ) : u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  rw [dotProduct_mulVec,← mulVec_transpose,symmetric,dotProduct_comm]

theorem completed_square {ι : Type} [Fintype ι] {A : Matrix ι ι ℚ}
    (symmetric : Aᵀ = A) {b x : ι → ℚ} (solve : A *ᵥ x = b) (d t : ℚ) (z : ι → ℚ) :
    extended A b d t z = form A (z+t • x) + (d-b ⬝ᵥ x)*t^2 := by
  unfold extended form
  have cross : x ⬝ᵥ (A *ᵥ z) = b ⬝ᵥ z := by
    rw [cross_symm symmetric x z,solve,dotProduct_comm]
  simp only [mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,smul_dotProduct,
    dotProduct_smul,solve,cross,dotProduct_comm z b,dotProduct_comm x b,smul_eq_mul]
  ring

theorem extend_of_solution {ι : Type} [Fintype ι] {A : Matrix ι ι ℚ}
    (symmetric : Aᵀ = A) {b x : ι → ℚ} (solve : A *ᵥ x = b) (d : ℚ) :
    (∀ t z, 0 ≤ extended A b d t z) ↔ Nonnegative A ∧ b ⬝ᵥ x ≤ d := by
  constructor
  · intro safe
    refine ⟨fun z => ?_,?_⟩
    · simpa [extended] using safe 0 z
    · have low := safe 1 (-x)
      rw [completed_square symmetric solve] at low
      simp only [one_smul,neg_add_cancel,form,Matrix.mulVec_zero,dotProduct_zero,
        zero_add,one_pow,mul_one] at low
      exact sub_nonneg.mp low
  · rintro ⟨safe,margin⟩ t z
    rw [completed_square symmetric solve]
    exact add_nonneg (safe _) (mul_nonneg (sub_nonneg.mpr margin) (sq_nonneg t))

theorem solution_of_safe_extension {ι : Type} [Fintype ι] {A : Matrix ι ι ℚ}
    (symmetric : Aᵀ = A) {b : ι → ℚ} {d : ℚ}
    (safe : ∀ t z, 0 ≤ extended A b d t z) : ∃ x, A *ᵥ x = b := by
  have orthogonal : b ∈ Cslib.BitString.orthogonal (LinearMap.ker A.mulVecLin) := by
    apply Cslib.BitString.mem_orthogonal.mpr
    intro y hy
    have kernel : A *ᵥ y = 0 := hy
    rw [dotProduct_comm y b]
    by_contra nonzero
    let scale : ℚ := -(d+1)/(2*(b ⬝ᵥ y))
    have low := safe 1 (scale • y)
    have cancel : 2 * (scale * (b ⬝ᵥ y)) = -(d+1) := by
      have denominator : 2*(b ⬝ᵥ y) ≠ 0 := mul_ne_zero (by decide) nonzero
      unfold scale
      field_simp
    simp only [extended,form,one_pow,mul_one,dotProduct_smul,smul_eq_mul,mulVec_smul,kernel,
      smul_zero,dotProduct_zero,add_zero] at low
    linarith only [low,cancel]
  rw [Cslib.BitString.orthogonal_ker_mulVecLin,symmetric] at orthogonal
  exact orthogonal

#print axioms extend_of_solution
#print axioms solution_of_safe_extension

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Schur
