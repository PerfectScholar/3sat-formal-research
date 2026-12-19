import ResidualSignedKernelAutarky
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Group all possible single-row slack directions using two rational eliminations. -/
namespace CanonicalResidual.SignedKernelAutarky.SingleSlack

open Cslib Cslib.Logic.PL Cslib.LinearAlgebra Matrix
open scoped BigOperators Matrix

set_option maxHeartbeats 4700000

abbrev Indices (p : Problem) := Fin p.1.length

theorem image_orthogonal {m n : Nat} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    (∃ x, A *ᵥ x = b) ↔ ∀ y, Aᵀ *ᵥ y = 0 → y ⬝ᵥ b = 0 := by
  constructor
  · rintro ⟨x,rfl⟩ y hy
    rw [← dotProduct_transpose_mulVec,hy,dotProduct_zero]
  · intro h
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff A.mulVecLin.range b).mp
    intro φ ann
    let y (i : Fin m) : ℚ := φ (Pi.single i 1)
    have repr (q : Fin m → ℚ) : φ q = y ⬝ᵥ q := by
      rw [LinearMap.pi_apply_eq_sum_univ φ q]
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro i _
      have unit : (fun j : Fin m => (if i = j then 1 else 0 : ℚ)) = Pi.single i 1 := by
        funext j
        simp [Pi.single_apply,eq_comm]
      rw [unit,smul_eq_mul,mul_comm]
    have zero : Aᵀ *ᵥ y = 0 := by
      apply dotProduct_eq_zero
      intro x
      rw [dotProduct_comm,dotProduct_transpose_mulVec,← repr]
      exact (Submodule.mem_dualAnnihilator φ).mp ann _ (LinearMap.mem_range_self _ x)
    rw [repr]
    exact h y zero

abbrev transposed (p : Problem) : RatTable :=
  ⟨(columns p).length,p.1.length,(columns p).map fun v => p.1.map fun c => entry c v⟩

theorem transposed_matrix (p : Problem) : (transposed p).toMatrix = (table p).toMatrixᵀ := by
  ext j i
  rw [Matrix.transpose_apply,table_entry p i j]
  have row : ((columns p).map fun v => p.1.map fun c => entry c v).getD j.val [] =
      p.1.map (fun c => entry c (columns p)[j.val]) := by
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using j.isLt),List.getElem_map]
  change (((columns p).map fun v => p.1.map fun c => entry c v).getD j.val []).getD i.val 0 = _
  rw [row,List.getD_eq_getElem _ _ (by simpa only [List.length_map] using i.isLt),List.getElem_map]

abbrev Vector (R : RatTable) := Fin R.numCols → ℚ

def vector (R : RatTable) (word : List ℚ) : Vector R := fun i => word.getD i.val 0

theorem span_kernel_words (R : RatTable) :
    Submodule.span ℚ (Set.range (fun i : Fin (ratKernelBasis R).length => vector R (ratKernelBasis R)[i.val])) =
      LinearMap.ker R.toMatrix.mulVecLin :=
  (rationalElim_spec R).2.2.2.2.2.2.2.2.2.2.2.2

theorem kernel_coord_zero (R : RatTable) (j : Fin R.numCols) :
    (∀ w ∈ ratKernelBasis R, w.getD j.val 0 = 0) ↔ ∀ x ∈ LinearMap.ker R.toMatrix.mulVecLin, x j = 0 := by
  rw [← span_kernel_words R]
  let read : Vector R →ₗ[ℚ] ℚ := LinearMap.proj j
  constructor
  · intro zero
    have span_le : Submodule.span ℚ (Set.range (fun i : Fin (ratKernelBasis R).length =>
        vector R (ratKernelBasis R)[i.val])) ≤ LinearMap.ker read := Submodule.span_le.mpr (by
      rintro _ ⟨i,rfl⟩
      exact zero _ (List.getElem_mem i.isLt))
    exact fun _ hx => span_le hx
  · intro zero w hw
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hw
    exact zero _ (Submodule.subset_span (Set.mem_range_self (⟨k,hk⟩ : Fin (ratKernelBasis R).length)))

def leftBasis (p : Problem) : List (List ℚ) := ratKernelBasis (transposed p)

def free (left : List (List ℚ)) (i : Nat) : Bool := left.all (fun word => word.getD i 0 == 0)

theorem free_exact (p : Problem) (i : Indices p) : free (leftBasis p) i.val = true ↔
    ∃ x : Vec p, (table p).toMatrix *ᵥ x = Pi.single i 1 := by
  rw [image_orthogonal]
  simp only [free,List.all_eq_true,beq_iff_eq,leftBasis,kernel_coord_zero (transposed p) i]
  rw [transposed_matrix]
  simp only [LinearMap.mem_ker,Matrix.mulVecLin_apply,dotProduct_single_one]

abbrev maskedWith (M : RatTable) (left : List (List ℚ)) : RatTable :=
  ⟨M.numRows,M.numCols,M.rows.zipIdx.map fun r => if free left r.2 then [] else r.1⟩

abbrev masked (p : Problem) : RatTable := maskedWith (table p) (leftBasis p)

theorem masked_entry (p : Problem) (i : Indices p) (j : Fin (columns p).length) :
    (masked p).toMatrix i j = if free (leftBasis p) i.val then 0 else (table p).toMatrix i j := by
  have hi : i.val < (table p).rows.length := by simp only [List.length_map]; exact i.isLt
  have hi' : i.val < ((table p).rows.zipIdx.map fun r => if free (leftBasis p) r.2 then [] else r.1).length :=
    by simpa only [List.length_map,List.length_zipIdx] using hi
  change (((table p).rows.zipIdx.map fun r => if free (leftBasis p) r.2 then [] else r.1).getD i.val []).getD j.val 0 = _
  rw [List.getD_eq_getElem _ _ hi',List.getElem_map,List.getElem_zipIdx]
  cases yes : free (leftBasis p) i.val with
  | false => simp [yes,RowTable.toMatrix_apply,RowTable.entry]
  | true => simp [yes]

theorem masked_mulVec (p : Problem) (x : Vec p) (i : Indices p) :
    ((masked p).toMatrix *ᵥ x) i = if free (leftBasis p) i.val then 0 else ((table p).toMatrix *ᵥ x) i := by
  calc
    ((masked p).toMatrix *ᵥ x) i = ∑ j : Fin (columns p).length,
        (if free (leftBasis p) i.val then 0 else (table p).toMatrix i j) * x j := by
      simp only [mulVec,dotProduct]
      exact Finset.sum_congr rfl (fun j _ => congrArg (fun a => a * x j) (masked_entry p i j))
    _ = _ := by cases free (leftBasis p) i.val <;> simp [mulVec,dotProduct]

theorem masked_kernel (p : Problem) (x : Vec p) : x ∈ LinearMap.ker (masked p).toMatrix.mulVecLin ↔
    ∀ i : Indices p, free (leftBasis p) i.val = false → ((table p).toMatrix *ᵥ x) i = 0 := by
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,funext_iff]
  constructor
  · intro zero i blocked
    have value := zero i
    change ((masked p).toMatrix *ᵥ x) i = 0 at value
    rwa [masked_mulVec p x i,blocked] at value
  · intro known i
    rw [masked_mulVec]
    cases yes : free (leftBasis p) i.val with
    | false => simpa using known i yes
    | true => simp

def Admissible (p : Problem) (x : Vec p) : Prop := (table p).toMatrix *ᵥ x = 0 ∨
  ∃ i : Indices p, ∃ t : ℚ, 0 < t ∧ (table p).toMatrix *ᵥ x = Pi.single i t

theorem admissible_kernel {p : Problem} {x : Vec p} (valid : Admissible p x) :
    x ∈ LinearMap.ker (masked p).toMatrix.mulVecLin := by
  apply (masked_kernel p x).mpr
  rcases valid with hz | ⟨i,t,pos,eq⟩
  · intro j _
    rw [hz]
    rfl
  · have free_i : free (leftBasis p) i.val = true := (free_exact p i).mpr ⟨t⁻¹ • x,by
      change (table p).toMatrix.mulVecLin (t⁻¹ • x) = Pi.single i 1
      rw [map_smul]
      change t⁻¹ • ((table p).toMatrix *ᵥ x) = Pi.single i 1
      rw [eq,← Pi.single_smul,smul_eq_mul,inv_mul_cancel₀ pos.ne']⟩
    intro j blocked
    have apart : j ≠ i := by
      rintro rfl
      rw [free_i] at blocked
      contradiction
    simp [eq,apart]

theorem single_support (p : Problem) (j : Fin (columns p).length) :
    (∃ x ∈ LinearMap.ker (masked p).toMatrix.mulVecLin, x j ≠ 0) ↔
    ∃ x, Admissible p x ∧ x j ≠ 0 := by
  constructor
  · classical
    rintro ⟨x,kernel,nonzero⟩
    by_contra no
    push Not at no
    let A := (table p).toMatrix.mulVecLin
    let lift (i : Indices p) : Vec p := if h : free (leftBasis p) i.val = true
      then Classical.choose ((free_exact p i).mp h) else 0
    have lift_good (i : Indices p) (h : free (leftBasis p) i.val = true) : A (lift i) = Pi.single i 1 := by
      change (table p).toMatrix *ᵥ (lift i) = _
      simp only [lift,dite_eq_left h]
      exact Classical.choose_spec ((free_exact p i).mp h)
    let y : Vec p := ∑ i : Indices p, (A x i) • lift i
    have eq : A y = A x := by
      rw [show y = ∑ i : Indices p, (A x i) • lift i from rfl,map_sum]
      funext i
      simp only [map_smul,Finset.sum_apply,Pi.smul_apply]
      rw [Finset.sum_eq_single i]
      · cases h : free (leftBasis p) i.val with
        | true => simp [lift_good i h]
        | false =>
          have hz := (masked_kernel p x).mp kernel i h
          change A x i = 0 at hz
          simp [hz]
      · intro k _ apart
        cases h : free (leftBasis p) k.val with
        | true => simp [lift_good k h,Ne.symm apart]
        | false =>
          have hz := (masked_kernel p x).mp kernel k h
          change A x k = 0 at hz
          simp [hz]
      · simp
    have yj : y j = 0 := by
      change (∑ i : Indices p, (A x i) • lift i) j = 0
      rw [Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro i _
      cases h : free (leftBasis p) i.val with
      | false => simp [lift,h]
      | true =>
        have zj := no (lift i) (Or.inr ⟨i,1,by norm_num,lift_good i h⟩)
        simp [zj]
    have kz := no (x-y) (Or.inl (by change A (x-y) = 0; rw [map_sub,eq,sub_self]))
    exact nonzero (by simpa [yj] using kz)
  · rintro ⟨x,valid,nonzero⟩
    exact ⟨x,admissible_kernel valid,nonzero⟩

#print axioms image_orthogonal
#print axioms free_exact
#print axioms masked_kernel
#print axioms single_support

end CanonicalResidual.SignedKernelAutarky.SingleSlack
