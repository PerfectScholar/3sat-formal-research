import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularLattice

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.LinearAlgebra
open scoped BigOperators Matrix
open Matrix
set_option maxHeartbeats 3000000

def rationalInput (n : Nat) (rs : Rows) : LinearSystemInput :=
  ⟨RowTable.tabulate rs.length n (fun i j=>(coeff (rs.getD i ([],0)) j:ℚ)),rs.map (fun r=>(r.2:ℚ))⟩

theorem rational_entry (n : Nat) (rs : Rows) (i : Fin rs.length) (j : Fin n) :
    (rationalInput n rs).matrix.toMatrix i j=(coeff rs[i.val] j.val:ℚ) := by
  change (RowTable.tabulate rs.length n (fun i j=>(coeff (rs.getD i ([],0)) j:ℚ))).entry i.val j.val=_
  rw [RowTable.entry_tabulate,ite_eq_left ⟨i.isLt,j.isLt⟩,List.getD_eq_getElem _ _ i.isLt]

theorem rational_system_exact (n : Nat) (rs : Rows) :
    (∃ q : Fin n→ℚ,(rationalInput n rs).matrix.toMatrix *ᵥ q=
      (fun i : Fin rs.length=>(rationalInput n rs).rhs.getD i.val 0))↔RationalFeasible n rs := by
  have rhs (i : Fin rs.length) : (rationalInput n rs).rhs.getD i.val 0=(rs[i.val].2:ℚ) := by
    have hi : i.val<(rs.map (fun r=>(r.2:ℚ))).length := by simp
    change (rs.map (fun r=>(r.2:ℚ))).getD i.val 0=_
    rw [List.getD_eq_getElem _ _ hi,List.getElem_map]
  have left (q : Nat→ℚ) (i : Fin rs.length) :
      ((rationalInput n rs).matrix.toMatrix *ᵥ (fun j : Fin n=>q j.val)) i=rationalValue n rs[i.val] q := by
    unfold Matrix.mulVec dotProduct rationalValue
    rw [←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    let jj : Fin n := ⟨j.val,j.isLt⟩
    exact congrArg (fun a : ℚ=>a*q j.val) (rational_entry n rs i jj)
  constructor
  · rintro ⟨q,fit⟩
    let z := fun j=>if h : j<n then q ⟨j,h⟩ else 0
    have eq : (fun j : Fin n=>z j.val)=q := funext (fun j=>by simp [z,j.isLt])
    refine ⟨z,?_⟩
    intro r rm
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp rm
    let a : Fin rs.length := ⟨i,hi⟩
    have h := congrFun fit a
    rw [←eq,left,rhs] at h
    change rationalValue n rs[i] z=(rs[i].2:ℚ) at h
    simpa only [e] using h
  · rintro ⟨z,fit⟩
    refine ⟨fun j=>z j.val,?_⟩
    funext i
    let ii : Fin rs.length := ⟨i.val,i.isLt⟩
    exact (left z ii).trans ((fit _ (List.getElem_mem ii.isLt)).trans (rhs ii).symm)

def rationalCheck (n : Nat) (rs : Rows) : Bool :=
  (ratSolve (rationalInput n rs)).solution.isSome

theorem rational_check_exact (n : Nat) (rs : Rows) :
    rationalCheck n rs=true↔RationalFeasible n rs := by
  let sys := rationalInput n rs
  have spec := ratSolve_spec sys
  change (ratSolve sys).solution.isSome=true↔_
  cases h : (ratSolve sys).solution with
  | none =>
    simp only [Option.isSome_none,Bool.false_eq_true,false_iff]
    exact fun fit=>(spec.2.mp h) ((rational_system_exact n rs).mpr fit)
  | some q =>
    simp only [Option.isSome_some,true_iff]
    exact (rational_system_exact n rs).mp ⟨fun j=>q.getD j.val 0,(spec.1 q h).2⟩

def scaleRow (n : Nat) (d : Int) (r : Row) : Row :=
  ((List.range n).map (fun i=>d*coeff r i),d*r.2)

theorem scale_value (n : Nat) (d : Int) (r : Row) (z : Nat→Int) :
    value n (scaleRow n d r) z=d*value n r z := by
  unfold value
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i im
  have entry : coeff (scaleRow n d r) i=d*coeff r i :=
    List.getD_map_range _ 0 (Finset.mem_range.mp im)
  rw [entry,mul_assoc]

theorem scale_exact (n : Nat) (k d : Int) (r : Row) (z : Nat→Int) (nz : d≠0) :
    Holds n (k*d) (scaleRow n d r) z↔Holds n k r z := by
  unfold Holds
  rw [scale_value]
  change Int.ModEq (k*d) (d*value n r z) (d*r.2)↔_
  rw [mul_comm k d]
  exact Int.ModEq.mul_left_cancel_iff' nz

def joinRows (n : Nat) (rs cs : Rows) : Rows :=
  rs++cs.map (scaleRow n (divisor n rs))

theorem join_exact (n : Nat) (rs cs : Rows) (k : Int) (z : Nat→Int) :
    (∀ r∈joinRows n rs cs,Holds n (k*divisor n rs) r z)↔
      (∀ r∈rs,Holds n (k*divisor n rs) r z)∧∀ r∈cs,Holds n k r z := by
  have nz := (divisor_positive n rs).ne'
  constructor
  · intro fit
    refine ⟨fun r rm=>fit r (List.mem_append_left _ rm),fun r rm=>?_⟩
    exact (scale_exact n k _ r z nz).mp (fit _ (List.mem_append_right _ (List.mem_map_of_mem rm)))
  · rintro ⟨fit,condition⟩ r rm
    rcases List.mem_append.mp rm with old|new
    · exact fit r old
    · obtain ⟨r0,r0m,rfl⟩ := List.mem_map.mp new
      exact (scale_exact n k _ r0 z nz).mpr (condition r0 r0m)

theorem residue_preserved (n : Nat) (k : Int) (r : Row) (z c : Nat→Int) :
    Int.ModEq k (value n r (fun i=>z i+k*c i)) (value n r z) := by
  apply Int.ModEq.sum
  intro i im
  apply Int.ModEq.mul_left
  exact Int.modEq_iff_dvd.mpr ⟨-c i,by ring⟩

def Restricted (n : Nat) (rs cs : Rows) (k : Int) : Prop :=
  ∃ z : Nat→Int,(∀ r∈rs,value n r z=r.2)∧∀ r∈cs,Holds n k r z

theorem restricted_congruence_exact (n : Nat) (rs cs : Rows) (k : Int) (pos : 0<k) :
    Restricted n rs cs k↔RationalFeasible n rs∧Feasible n (k*divisor n rs) (joinRows n rs cs) := by
  constructor
  · rintro ⟨z,fit,cond⟩
    refine ⟨integer_rational n rs ⟨z,fit⟩,z,(join_exact n rs cs k z).mpr ⟨?_,cond⟩⟩
    intro r rm
    rw [Holds,fit r rm]
  · rintro ⟨ratFit,z,fit⟩
    obtain ⟨source,cond⟩ := (join_exact n rs cs k z).mp fit
    obtain ⟨c,exactFit⟩ := correction n rs k pos ratFit z source
    refine ⟨fun i=>z i+k*c i,exactFit,?_⟩
    intro r rm
    exact (residue_preserved n k r z c).trans (cond r rm)

def restrictedSolve (n : Nat) (rs cs : Rows) (k : Int) : Bool :=
  if 0<k then rationalCheck n rs && solve n (k*divisor n rs) (joinRows n rs cs) else false

theorem restricted_solve_exact (n : Nat) (rs cs : Rows) (k : Int) (pos : 0<k) :
    restrictedSolve n rs cs k=true↔Restricted n rs cs k := by
  rw [restrictedSolve,ite_eq_left pos,Bool.and_eq_true,rational_check_exact,
    solve_exact _ _ _ (mul_pos pos (divisor_positive n rs))]
  exact (restricted_congruence_exact n rs cs k pos).symm

def integerSolve (n : Nat) (rs : Rows) : Bool := restrictedSolve n rs [] 1

theorem integer_solve_exact (n : Nat) (rs : Rows) :
    integerSolve n rs=true↔IntegralFeasible n rs := by
  rw [integerSolve,restricted_solve_exact _ _ _ _ (by norm_num)]
  simp [Restricted,IntegralFeasible]

#print axioms rational_system_exact
#print axioms rational_check_exact
#print axioms scale_exact
#print axioms join_exact
#print axioms residue_preserved
#print axioms restricted_congruence_exact
#print axioms restricted_solve_exact
#print axioms integer_solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice

