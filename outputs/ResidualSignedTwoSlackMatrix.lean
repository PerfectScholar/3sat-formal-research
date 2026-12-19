import ResidualSignedTwoSlackGenerators

namespace CanonicalResidual.SignedKernelAutarky.TwoSlack

open Cslib Cslib.LinearAlgebra Matrix
open scoped BigOperators Matrix
open SingleSlack (Indices)

set_option maxHeartbeats 4500000

abbrev joined (p : Problem) : RatTable :=
  ⟨p.1.length,(columns p).length + p.1.length,
    (table p).rows.zipIdx.map fun r =>
      r.1 ++ (generators p).map (fun g => -g.getD r.2 0)⟩

def original (p : Problem) (z : SingleSlack.Vector (joined p)) : Vec p :=
  fun j => z (Fin.castAdd p.1.length j)

private theorem joined_row (p : Problem) (i : Indices p) :
    (joined p).rows.getD i.val [] =
      (table p).rows[i.val]'(by simpa only [List.length_map] using i.isLt) ++
        (generators p).map (fun g => -g.getD i.val 0) := by
  have hi : i.val < (joined p).rows.length := by
    simpa only [List.length_map,List.length_zipIdx] using i.isLt
  rw [List.getD_eq_getElem _ _ hi]
  simp

private theorem row_length (p : Problem) (i : Indices p) :
    ((table p).rows[i.val]'(by simpa only [List.length_map] using i.isLt)).length = (columns p).length := by
  simp

private theorem joined_left (p : Problem) (i : Indices p) (j : Fin (columns p).length) :
    (joined p).toMatrix i (Fin.castAdd p.1.length j) = (table p).toMatrix i j := by
  have hi : i.val < (table p).rows.length := by simpa only [List.length_map] using i.isLt
  have hj : j.val < ((table p).rows[i.val]).length := (row_length p i).symm ▸ j.isLt
  have bound : j.val < ((table p).rows[i.val] ++ (generators p).map (fun g => -g.getD i.val 0)).length := by
    rw [List.length_append]
    exact Nat.lt_of_lt_of_le hj (Nat.le_add_right ..)
  change ((joined p).rows.getD i.val []).getD j.val 0 = ((table p).rows.getD i.val []).getD j.val 0
  rw [joined_row,List.getD_eq_getElem _ _ hi,
    List.getD_eq_getElem _ _ bound,
    List.getElem_append_left hj,List.getD_eq_getElem _ _ hj]

private theorem joined_right (p : Problem) (i k : Indices p) :
    (joined p).toMatrix i (Fin.natAdd (columns p).length k) = -genVec p k i := by
  have hk : k.val < (generators p).length := by simpa only [generators_length] using k.isLt
  have bound : (columns p).length + k.val <
      ((table p).rows[i.val]'(by simpa only [List.length_map] using i.isLt) ++
        (generators p).map (fun g => -g.getD i.val 0)).length := by
    rw [List.length_append,row_length,List.length_map]
    exact Nat.add_lt_add_left hk _
  have beyond : ((table p).rows[i.val]'(by simpa only [List.length_map] using i.isLt)).length ≤
      (columns p).length + k.val := by rw [row_length]; exact Nat.le_add_right ..
  change ((joined p).rows.getD i.val []).getD ((columns p).length+k.val) 0 = _
  rw [joined_row,List.getD_eq_getElem _ _ bound,List.getElem_append_right beyond]
  simp only [List.getElem_map,List.length_map,Nat.add_sub_cancel_left,genVec,List.getD_eq_getElem _ _ hk]

theorem joined_kernel (p : Problem) (z : SingleSlack.Vector (joined p)) :
    z ∈ LinearMap.ker (joined p).toMatrix.mulVecLin ↔
    (table p).toMatrix *ᵥ original p z = ∑ k : Indices p, z (Fin.natAdd (columns p).length k) • genVec p k := by
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,funext_iff,funext_iff]
  apply forall_congr'
  intro i
  change (∑ j : Fin ((columns p).length + p.1.length), (joined p).toMatrix i j * z j) = 0 ↔
    (∑ j : Fin (columns p).length, (table p).toMatrix i j * original p z j) =
      (∑ k : Indices p, z (Fin.natAdd (columns p).length k) • genVec p k) i
  simp only [Fin.sum_univ_add,joined_left,joined_right,original,mul_neg,Finset.sum_neg_distrib,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← sub_eq_add_neg,sub_eq_zero,mul_comm]

theorem two_support (p : Problem) (j : Fin (columns p).length) :
    (∃ z ∈ LinearMap.ker (joined p).toMatrix.mulVecLin, original p z j ≠ 0) ↔
    ∃ x, Admissible p x ∧ x j ≠ 0 := by
  constructor
  · classical
    rintro ⟨z,kernel,nonzero⟩
    by_contra no
    push Not at no
    let A := (table p).toMatrix.mulVecLin
    let lift (k : Indices p) : Vec p := Classical.choose (genVec_feasible p k).2
    have lift_good (k : Indices p) : A (lift k) = genVec p k := Classical.choose_spec (genVec_feasible p k).2
    have lift_adm (k : Indices p) : Admissible p (lift k) := by
      change Small p (A (lift k))
      rw [lift_good]
      exact (genVec_feasible p k).1
    let y : Vec p := ∑ k : Indices p, z (Fin.natAdd (columns p).length k) • lift k
    have eq : A y = A (original p z) := by
      change A (∑ k : Indices p, z (Fin.natAdd (columns p).length k) • lift k) = _
      simp only [map_sum,map_smul,lift_good]
      exact ((joined_kernel p z).mp kernel).symm
    have yj : y j = 0 := by simp [y,no _ (lift_adm _)]
    have rem : Admissible p (original p z - y) :=
      Or.inl (by change A (original p z - y) = 0; rw [map_sub,eq,sub_self])
    exact nonzero (by simpa [yj] using no _ rem)
  · rintro ⟨x,valid,nonzero⟩
    have mem := admissible_span valid
    obtain ⟨w,hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp mem
    let z : SingleSlack.Vector (joined p) := Fin.addCases x w
    have orig : original p z = x := by funext k; simp [original,z]
    refine ⟨z,(joined_kernel p z).mpr ?_,by rwa [orig]⟩
    simpa [z,orig] using hw.symm

#print axioms joined_kernel
#print axioms two_support

end CanonicalResidual.SignedKernelAutarky.TwoSlack
