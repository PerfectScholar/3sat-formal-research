import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularLatticeBank
import Mathlib.Data.Nat.Factorization.Basic

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice

open Cslib Cslib.Logic.PL Cslib.Complexity
open scoped BigOperators
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
set_option maxHeartbeats 3000000

def liftParity (n : Nat) (rs : Rows) (a : Nat→Bool) : Prop :=
  ∃ z : Nat→Int,Dyadic.Matches z a∧∀ r∈rs,value n r z=r.2

theorem divisor_odd_part (n : Nat) (rs : Rows) :
    ∃ t m : Nat,Odd m∧2*divisor n rs=(m:Int)*Dyadic.modulus (t+1) := by
  let d := Precision.denominator rs.length (columns n rs)
  have dp : 0<d := Precision.denominator_positive _ _
  obtain ⟨t,m,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd dp.ne'
  refine ⟨t,m,odd,?_⟩
  change 2*(d:Int)=(m:Int)*Dyadic.modulus (t+1)
  rw [eq]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Dyadic.modulus,pow_succ]
  ring

theorem mixed_value (n : Nat) (r : Row) (s : Int) (z x : Nat→Int) :
    value n r (fun i=>s*z i+(1-s)*x i)=s*value n r z+(1-s)*value n r x := by
  unfold value
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem odd_mix_matches (m : Nat) (odd : Odd m) (z x : Nat→Int) (a : Nat→Bool)
    (fit : Dyadic.Matches z a) : Dyadic.Matches (fun i=>(m:Int)*z i+(1-(m:Int))*x i) a := by
  obtain ⟨s,eq⟩ := odd
  have castEq : (m:Int)=2*(s:Int)+1 := by exact_mod_cast eq
  intro i
  apply Int.ModEq.trans _ (fit i)
  apply Int.modEq_iff_dvd.mpr
  refine ⟨(s:Int)*(x i-z i),?_⟩
  rw [castEq]
  ring

theorem odd_mix_congruence (n : Nat) (rs : Rows) (t m : Nat)
    (decomp : 2*divisor n rs=(m:Int)*Dyadic.modulus (t+1))
    (z x : Nat→Int) (dyadicFit : ∀ r∈rs,Dyadic.Holds n (t+1) r z)
    (intFit : ∀ r∈rs,value n r x=r.2) :
    ∀ r∈rs,Holds n (2*divisor n rs) r (fun i=>(m:Int)*z i+(1-(m:Int))*x i) := by
  intro r rm
  have h : Int.ModEq (Dyadic.modulus (t+1)) (value n r z) r.2 := dyadicFit r rm
  obtain ⟨c,e⟩ := Int.modEq_iff_dvd.mp h
  apply Int.modEq_iff_dvd.mpr
  refine ⟨c,?_⟩
  rw [mixed_value,intFit r rm,decomp]
  calc
    _ = (m:Int)*(r.2-value n r z) := by ring
    _ = _ := by rw [e]; ring

theorem parity_image_exact (n : Nat) (rs : Rows) (a : Nat→Bool) :
    liftParity n rs a↔IntegralFeasible n rs∧(Precision.completeBoard n rs).Holds a := by
  constructor
  · rintro ⟨z,matchZ,fit⟩
    refine ⟨⟨z,fit⟩,(Precision.full_dyadic_projection n rs a).mpr ?_⟩
    intro k
    exact ⟨z,matchZ,fun r rm=>by rw [Dyadic.Holds,fit r rm]⟩
  · rintro ⟨⟨x,xfit⟩,dyadic⟩
    obtain ⟨t,m,odd,decomp⟩ := divisor_odd_part n rs
    obtain ⟨z,matchZ,zfit⟩ := (Precision.full_dyadic_projection n rs a).mp dyadic (t+1)
    let y := fun i=>(m:Int)*z i+(1-(m:Int))*x i
    have matchs : Dyadic.Matches y a := odd_mix_matches m odd z x a matchZ
    have fit := odd_mix_congruence n rs t m decomp z x zfit xfit
    have rational := integer_rational n rs ⟨x,xfit⟩
    exact (projection_exact n rs 2 (by norm_num) (fun i=>PrimitiveModFour.truth (a i))).mpr
      ⟨rational,y,matchs,fit⟩

def integerBoard (n : Nat) (rs : Rows) : Equations :=
  if integerSolve n rs then Precision.completeBoard n rs else [⟨[],true⟩]

theorem integer_board_exact (n : Nat) (rs : Rows) (a : Nat→Bool) :
    (integerBoard n rs).Holds a↔liftParity n rs a := by
  rw [parity_image_exact,←integer_solve_exact]
  cases h : integerSolve n rs <;> simp [integerBoard,h,AffineSystem.Holds,AffineEquation.Holds]

theorem integer_board_scope (n : Nat) (rs : Rows) (e : Eqn) (em : e∈integerBoard n rs) :
    ∀ i∈e.vars,i<n := by
  cases h : integerSolve n rs with
  | false =>
    simp only [integerBoard,h,Bool.false_eq_true,ite_false,List.mem_singleton] at em
    subst e
    simp
  | true =>
    exact Precision.board_scope n rs e (by simpa [integerBoard,h] using em)

theorem integer_board_span (n : Nat) (rs : Rows) (a : Nat→Bool) :
    (integerBoard n rs).Holds a↔IntegralFeasible n rs∧Precision.SpanParity n rs a := by
  rw [integer_board_exact,parity_image_exact,Precision.complete_span_exact]

#print axioms divisor_odd_part
#print axioms odd_mix_matches
#print axioms odd_mix_congruence
#print axioms parity_image_exact
#print axioms integer_board_exact
#print axioms integer_board_scope
#print axioms integer_board_span

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice

