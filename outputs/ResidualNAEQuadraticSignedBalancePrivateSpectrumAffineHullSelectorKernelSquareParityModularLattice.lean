import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularSolver
import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.LinearAlgebra
open scoped BigOperators Matrix
open Matrix
set_option maxHeartbeats 3000000

def columns (n : Nat) (rs : Rows) : Rows :=
  (List.range n).map fun i=>(rs.map (fun r=>coeff r i),0)

theorem columns_length (n : Nat) (rs : Rows) : (columns n rs).length=n := by simp [columns]

def divisor (n : Nat) (rs : Rows) : Int :=
  Precision.denominator rs.length (columns n rs)

theorem divisor_positive (n : Nat) (rs : Rows) : 0<divisor n rs := by
  unfold divisor
  exact_mod_cast Precision.denominator_positive rs.length (columns n rs)

def rationalValue (n : Nat) (r : Row) (z : Nat→ℚ) : ℚ :=
  ∑ i∈Finset.range n,(coeff r i:ℚ)*z i

def RationalFeasible (n : Nat) (rs : Rows) : Prop :=
  ∃ z : Nat→ℚ,∀ r∈rs,rationalValue n r z=(r.2:ℚ)

def IntegralFeasible (n : Nat) (rs : Rows) : Prop :=
  ∃ z : Nat→Int,∀ r∈rs,value n r z=r.2

theorem cast_value (n : Nat) (r : Row) (z : Nat→Int) :
    rationalValue n r (fun i=>(z i:ℚ))=(value n r z:ℚ) := by
  simp [rationalValue,value]

theorem integer_rational (n : Nat) (rs : Rows) (h : IntegralFeasible n rs) : RationalFeasible n rs := by
  obtain ⟨z,fit⟩ := h
  exact ⟨fun i=>(z i:ℚ),fun r rm=>by rw [cast_value,fit r rm]⟩

theorem column_cell (n : Nat) (rs : Rows) (i : Fin (columns n rs).length) (j : Nat) :
    Precision.integerCell rs.length (columns n rs)[i.val] j =
      if h : j<rs.length then coeff rs[j] i.val else 0 := by
  have ilt : i.val<n := by simpa only [columns_length] using i.isLt
  have row : (columns n rs)[i.val]=(rs.map (fun r=>coeff r i.val),0) := by
    simp [columns]
  rw [row]
  unfold Precision.integerCell
  split
  · rename_i h
    have jm : j<(rs.map (fun r=>coeff r i.val)).length := by simpa using h
    change (rs.map (fun r=>coeff r i.val)).getD j 0=coeff rs[j] i.val
    rw [List.getD_eq_getElem _ _ jm,List.getElem_map]
  · rename_i h
    rfl

theorem combination_span (n : Nat) (rs : Rows) (z : Nat→ℚ) :
    (fun j : Fin (rs.length+1)=>if h : j.val<rs.length then rationalValue n rs[j.val] z else 0) ∈
      Submodule.span ℚ (Set.range (Precision.source rs.length (columns n rs))) := by
  apply (Submodule.mem_span_range_iff_exists_fun ℚ).mpr
  refine ⟨fun i=>z i.val,?_⟩
  funext j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Precision.source_entry,column_cell]
  by_cases hj : j.val<rs.length
  · simp only [dite_eq_left hj]
    calc
      _ = ∑ i∈Finset.range (columns n rs).length,z i*(coeff rs[j.val] i:ℚ) :=
        Fin.sum_univ_eq_sum_range (fun i=>z i*(coeff rs[j.val] i:ℚ)) _
      _ = _ := by
        rw [columns_length,rationalValue]
        apply Finset.sum_congr rfl
        intro i _
        ring
  · simp [hj]

theorem multiply_integral (n : Nat) (rs : Rows) (w : Fin (rs.length+1)→Int)
    (inSpan : (fun j=>(w j:ℚ)) ∈ Submodule.span ℚ (Set.range (Precision.source rs.length (columns n rs)))) :
    ∃ c : Nat→Int,∀ j : Fin rs.length,value n rs[j.val] c=divisor n rs*w (j.castSucc) := by
  obtain ⟨u,rep⟩ := Precision.integer_span_multiplier rs.length (columns n rs) w inSpan
  let c := fun i=>if h : i<(columns n rs).length then u ⟨i,h⟩ else 0
  refine ⟨c,fun j=>?_⟩
  have eq := rep j.castSucc
  simp only [Fin.val_castSucc,column_cell,dite_eq_left j.isLt] at eq
  unfold divisor
  rw [←eq]
  unfold value
  calc
    _ = ∑ i∈Finset.range (columns n rs).length,coeff rs[j.val] i*c i := by rw [columns_length]
    _ = ∑ i : Fin (columns n rs).length,coeff rs[j.val] i.val*c i.val :=
      (Fin.sum_univ_eq_sum_range (fun i=>coeff rs[j.val] i*c i) _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp [c,i.isLt,mul_comm]

theorem rational_difference (n : Nat) (rs : Rows) (q : Nat→ℚ) (z : Nat→Int) (M : Int)
    (fit : ∀ r∈rs,rationalValue n r q=(r.2:ℚ)) :
    ∀ r∈rs,rationalValue n r (fun i=>(q i-(z i:ℚ))/(M:ℚ))=
      ((r.2:ℚ)-(value n r z:ℚ))/(M:ℚ) := by
  intro r rm
  have h : rationalValue n r (fun i=>(q i-(z i:ℚ))/(M:ℚ))=
      (rationalValue n r q-rationalValue n r (fun i=>(z i:ℚ)))/(M:ℚ) := by
    unfold rationalValue
    rw [←Finset.sum_sub_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h,fit r rm,cast_value]

theorem correction (n : Nat) (rs : Rows) (k : Int) (pos : 0<k)
    (ratFit : RationalFeasible n rs) (z : Nat→Int)
    (fit : ∀ r∈rs,Holds n (k*divisor n rs) r z) :
    ∃ c : Nat→Int,∀ r∈rs,value n r (fun i=>z i+k*c i)=r.2 := by
  obtain ⟨q,qfit⟩ := ratFit
  let M := k*divisor n rs
  have nz : M≠0 := (mul_pos pos (divisor_positive n rs)).ne'
  let w : Fin (rs.length+1)→Int := fun j=>
    if h : j.val<rs.length then (rs[j.val].2-value n rs[j.val] z)/M else 0
  have rem (r : Row) (rm : r∈rs) : M*((r.2-value n r z)/M)=r.2-value n r z := by
    have dvd : M∣r.2-value n r z := Int.modEq_iff_dvd.mp (fit r rm)
    exact Int.mul_ediv_cancel' dvd
  have wEq (j : Fin (rs.length+1)) :
      (w j:ℚ)=if h : j.val<rs.length then rationalValue n rs[j.val] (fun i=>(q i-(z i:ℚ))/(M:ℚ)) else 0 := by
    by_cases h : j.val<rs.length
    · simp only [w,dite_eq_left h]
      rw [rational_difference n rs q z M qfit _ (List.getElem_mem h)]
      have a := rem rs[j.val] (List.getElem_mem h)
      have aQ : (M:ℚ)*(((rs[j.val].2-value n rs[j.val] z)/M:Int):ℚ) =
        (rs[j.val].2:ℚ)-(value n rs[j.val] z:ℚ) := by exact_mod_cast a
      apply (eq_div_iff (Int.cast_ne_zero.mpr nz)).mpr
      simpa [mul_comm] using aQ
    · simp [w,h]
  have span : (fun j=>(w j:ℚ))∈Submodule.span ℚ (Set.range (Precision.source rs.length (columns n rs))) := by
    rw [show (fun j=>(w j:ℚ))=(fun j : Fin (rs.length+1)=>
      if h : j.val<rs.length then rationalValue n rs[j.val] (fun i=>(q i-(z i:ℚ))/(M:ℚ)) else 0) from funext wEq]
    exact combination_span n rs _
  obtain ⟨c,cfit⟩ := multiply_integral n rs w span
  refine ⟨c,fun r rm=>?_⟩
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp rm
  let a : Fin rs.length := ⟨j,hj⟩
  have e := cfit a
  simp only [w,Fin.val_castSucc,dite_eq_left a.isLt] at e
  change value n rs[j] c=divisor n rs*((rs[j].2-value n rs[j] z)/M) at e
  rw [eq] at e
  have linear : value n r (fun i=>z i+k*c i)=value n r z+k*value n r c := by
    unfold value
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [linear,e]
  calc
    _ = value n r z+M*((r.2-value n r z)/M) := by dsimp [M]; ring
    _ = r.2 := by rw [rem r rm]; ring

theorem projection_exact (n : Nat) (rs : Rows) (k : Int) (pos : 0<k) (target : Nat→Int) :
    (∃ z : Nat→Int,(∀ i,Int.ModEq k (z i) (target i))∧∀ r∈rs,value n r z=r.2) ↔
      RationalFeasible n rs ∧
      ∃ z : Nat→Int,(∀ i,Int.ModEq k (z i) (target i))∧∀ r∈rs,Holds n (k*divisor n rs) r z := by
  constructor
  · rintro ⟨z,matchZ,fit⟩
    refine ⟨integer_rational n rs ⟨z,fit⟩,z,matchZ,?_⟩
    intro r rm
    rw [Holds,fit r rm]
  · rintro ⟨ratFit,z,matchZ,fit⟩
    obtain ⟨c,exactFit⟩ := correction n rs k pos ratFit z fit
    refine ⟨fun i=>z i+k*c i,fun i=>?_,exactFit⟩
    apply Int.ModEq.trans _ (matchZ i)
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-c i,by ring⟩

theorem integer_exact (n : Nat) (rs : Rows) :
    IntegralFeasible n rs ↔ RationalFeasible n rs ∧ Feasible n (divisor n rs) rs := by
  constructor
  · rintro ⟨z,fit⟩
    refine ⟨integer_rational n rs ⟨z,fit⟩,z,?_⟩
    intro r rm
    rw [Holds,fit r rm]
  · rintro ⟨ratFit,z,fit⟩
    have h : ∀ r∈rs,Holds n (1*divisor n rs) r z := by
      intro r rm
      rw [one_mul]
      exact fit r rm
    obtain ⟨c,fit'⟩ := correction n rs 1 (by norm_num) ratFit z h
    exact ⟨_,fit'⟩

#print axioms divisor_positive
#print axioms column_cell
#print axioms combination_span
#print axioms multiply_integral
#print axioms correction
#print axioms projection_exact
#print axioms integer_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice

