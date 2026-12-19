import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityDyadicFeedbackSolver
import Mathlib.Data.Int.DivMod
import Mathlib.Data.Int.GCD

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular

open Cslib Cslib.Logic.PL Cslib.Complexity
open scoped BigOperators
set_option maxHeartbeats 2500000

def Holds (n : Nat) (m : Int) (r : Row) (z : Nat→Int) : Prop :=
  Int.ModEq m (value n r z) r.2

def Bounded (n : Nat) (m : Int) (r : Row) : Prop :=
  r.1.length=n ∧ (∀ x∈r.1,0≤x ∧ x<m) ∧ 0≤r.2 ∧ r.2<m

def norm (n : Nat) (m : Int) (r : Row) : Row :=
  ((List.range n).map (fun i=>coeff r i%m),r.2%m)

theorem norm_coeff (n : Nat) (m : Int) (r : Row) (i : Nat) (hi : i<n) :
    coeff (norm n m r) i=coeff r i%m := List.getD_map_range _ 0 hi

theorem norm_bounded (n : Nat) (m : Int) (pos : 0<m) (r : Row) : Bounded n m (norm n m r) := by
  refine ⟨by simp [norm],?_,Int.emod_nonneg _ pos.ne',Int.emod_lt_of_pos _ pos⟩
  intro x xm
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp xm
  exact ⟨Int.emod_nonneg _ pos.ne',Int.emod_lt_of_pos _ pos⟩

theorem bounded_coeff (n : Nat) (m : Int) (r : Row) (ok : Bounded n m r) (i : Nat) (hi : i<n) :
    0≤coeff r i ∧ coeff r i<m := by
  have inside : i<r.1.length := ok.1.symm ▸ hi
  rw [coeff,List.getD_eq_getElem _ _ inside]
  exact ok.2.1 _ (List.getElem_mem inside)

theorem norm_exact (n : Nat) (m : Int) (r : Row) (z : Nat→Int) :
    Holds n m (norm n m r) z↔Holds n m r z := by
  have h : Int.ModEq m (value n (norm n m r) z) (value n r z) := by
    apply Int.ModEq.sum
    intro i im
    rw [norm_coeff n m r i (Finset.mem_range.mp im)]
    exact (Int.mod_modEq _ _).mul_right _
  exact ⟨fun h1=>h.symm.trans (h1.trans (Int.mod_modEq _ _)),
    fun h1=>h.trans (h1.trans (Int.mod_modEq _ _).symm)⟩

def difference (n : Nat) (q : Int) (p r : Row) : Row :=
  ((List.range n).map (fun i=>coeff p i-q*coeff r i),p.2-q*r.2)

def subRow (n : Nat) (m q : Int) (p r : Row) : Row := norm n m (difference n q p r)

theorem difference_coeff (n : Nat) (q : Int) (p r : Row) (i : Nat) (hi : i<n) :
    coeff (difference n q p r) i=coeff p i-q*coeff r i := List.getD_map_range _ 0 hi

theorem difference_value (n : Nat) (q : Int) (p r : Row) (z : Nat→Int) :
    value n (difference n q p r) z=value n p z-q*value n r z := by
  unfold value
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i im
  rw [difference_coeff n q p r i (Finset.mem_range.mp im)]
  ring

theorem sub_exact (n : Nat) (m q : Int) (p r : Row) (z : Nat→Int) (base : Holds n m r z) :
    Holds n m (subRow n m q p r) z↔Holds n m p z := by
  rw [subRow,norm_exact]
  change Int.ModEq m (value n (difference n q p r) z) (p.2-q*r.2)↔_
  rw [difference_value]
  constructor
  · intro h
    simpa only [Holds,sub_add_cancel] using h.add (base.mul_left q)
  · intro h
    exact h.sub (base.mul_left q)

theorem sub_coeff (n : Nat) (m q : Int) (p r : Row) (i : Nat) (hi : i<n) :
    coeff (subRow n m q p r) i=(coeff p i-q*coeff r i)%m := by
  rw [subRow,norm_coeff n m _ i hi,difference_coeff n q p r i hi]

abbrev Pair := Row×Row

def pairStep (n : Nat) (m : Int) (i : Nat) (p : Pair) : Pair :=
  if coeff p.2 i=0 then p else
    (p.2,subRow n m (coeff p.1 i/coeff p.2 i) p.1 p.2)

def PairBound (n : Nat) (m : Int) (p : Pair) : Prop := Bounded n m p.1∧Bounded n m p.2

def PairHolds (n : Nat) (m : Int) (p : Pair) (z : Nat→Int) : Prop :=
  Holds n m p.1 z∧Holds n m p.2 z

theorem pair_bounded (n : Nat) (m : Int) (i : Nat) (p : Pair) (pos : 0<m)
    (ok : PairBound n m p) : PairBound n m (pairStep n m i p) := by
  unfold pairStep
  split
  · exact ok
  · exact ⟨ok.2,norm_bounded n m pos _⟩

theorem pair_exact (n : Nat) (m : Int) (i : Nat) (p : Pair) (z : Nat→Int) :
    PairHolds n m (pairStep n m i p) z↔PairHolds n m p z := by
  unfold pairStep
  split
  · rfl
  · change Holds n m p.2 z∧Holds n m (subRow n m (coeff p.1 i/coeff p.2 i) p.1 p.2) z↔_
    exact ⟨fun ⟨h,r⟩=>⟨(sub_exact _ _ _ _ _ _ h).mp r,h⟩,
      fun ⟨h,r⟩=>⟨r,(sub_exact _ _ _ _ _ _ r).mpr h⟩⟩

theorem pair_remainder (n : Nat) (m : Int) (i : Nat) (p : Pair) (hi : i<n) (ok : PairBound n m p)
    (active : coeff p.2 i≠0) :
    coeff (pairStep n m i p).1 i=coeff p.2 i ∧
      coeff (pairStep n m i p).2 i=coeff p.1 i%coeff p.2 i := by
  have b := bounded_coeff n m p.2 ok.2 i hi
  have bp : 0<coeff p.2 i := by omega
  rw [pairStep,ite_eq_right active]
  refine ⟨rfl,?_⟩
  rw [sub_coeff n m _ _ _ i hi]
  have rem : coeff p.1 i-(coeff p.1 i/coeff p.2 i)*coeff p.2 i=coeff p.1 i%coeff p.2 i := by
    have eq := Int.ediv_mul_add_emod (coeff p.1 i) (coeff p.2 i)
    linarith
  rw [rem,Int.emod_eq_of_lt (Int.emod_nonneg _ active) ((Int.emod_lt_of_pos _ bp).trans b.2)]

theorem pair_zero_preserved (n : Nat) (m : Int) (i j : Nat) (p : Pair)
    (hj : j<n) (first : coeff p.1 j=0) (second : coeff p.2 j=0) :
    coeff (pairStep n m i p).1 j=0 ∧ coeff (pairStep n m i p).2 j=0 := by
  unfold pairStep
  split
  · exact ⟨first,second⟩
  · refine ⟨second,?_⟩
    rw [sub_coeff n m _ _ _ j hj,first,second,mul_zero,sub_zero,Int.zero_emod]

theorem pair_two_steps_halve (n : Nat) (m : Int) (i : Nat) (p : Pair)
    (hi : i<n) (pos : 0<m) (ok : PairBound n m p) :
    2*coeff (pairStep n m i (pairStep n m i p)).2 i≤coeff p.2 i := by
  by_cases zero : coeff p.2 i=0
  · simp [pairStep,zero]
  · have first := pair_remainder n m i p hi ok zero
    let t := pairStep n m i p
    have vt := pair_bounded n m i p pos ok
    have b := bounded_coeff n m p.2 ok.2 i hi
    have bp : 0<coeff p.2 i := by omega
    have rem : coeff t.2 i=coeff p.1 i%coeff p.2 i := first.2
    have main : coeff t.1 i=coeff p.2 i := first.1
    have nonneg := (bounded_coeff n m t.2 vt.2 i hi).1
    have small : coeff t.2 i<coeff p.2 i := by rw [rem]; exact Int.emod_lt_of_pos _ bp
    change 2*coeff (pairStep n m i t).2 i≤coeff p.2 i
    by_cases zt : coeff t.2 i=0
    · simp [pairStep,zt]; omega
    · have second := pair_remainder n m i t hi vt zt
      rw [second.2,main]
      have tp : 0<coeff t.2 i := by omega
      by_cases h : 2*coeff t.2 i≤coeff p.2 i
      · have lt := Int.emod_lt_of_pos (coeff p.2 i) tp
        omega
      · have eq : coeff p.2 i%coeff t.2 i=coeff p.2 i-coeff t.2 i := by
          rw [Int.emod_eq_sub_self_emod,Int.emod_eq_of_lt (by omega) (by omega)]
        rw [eq]
        omega

theorem pair_iterate_bounded (n : Nat) (m : Int) (i : Nat) (p : Pair) (pos : 0<m)
    (ok : PairBound n m p) (fuel : Nat) : PairBound n m ((pairStep n m i)^[fuel] p) := by
  induction fuel with
  | zero => exact ok
  | succ k ih => rw [Function.iterate_succ_apply']; exact pair_bounded _ _ _ _ pos ih

theorem pair_iterate_exact (n : Nat) (m : Int) (i : Nat) (p : Pair) (fuel : Nat) (z : Nat→Int) :
    PairHolds n m ((pairStep n m i)^[fuel] p) z↔PairHolds n m p z := by
  induction fuel with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (pair_exact _ _ _ _ _).trans ih

theorem pair_iterate_zero (n : Nat) (m : Int) (i j : Nat) (p : Pair) (fuel : Nat)
    (hj : j<n) (h1 : coeff p.1 j=0) (h2 : coeff p.2 j=0) :
    coeff ((pairStep n m i)^[fuel] p).1 j=0 ∧ coeff ((pairStep n m i)^[fuel] p).2 j=0 := by
  induction fuel with
  | zero => exact ⟨h1,h2⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact pair_zero_preserved _ _ _ _ _ hj ih.1 ih.2

theorem pair_iterate_clears (n : Nat) (m : Int) (i : Nat) (p : Pair) (k : Nat)
    (hi : i<n) (pos : 0<m) (ok : PairBound n m p) (bound : coeff p.2 i<(2:Int)^k) :
    coeff ((pairStep n m i)^[2*k] p).2 i=0 := by
  induction k generalizing p with
  | zero =>
    simp only [pow_zero] at bound
    have nonneg := (bounded_coeff n m p.2 ok.2 i hi).1
    change coeff p.2 i=0
    omega
  | succ k ih =>
    let next := pairStep n m i (pairStep n m i p)
    have valid : PairBound n m next := pair_bounded _ _ _ _ pos (pair_bounded _ _ _ _ pos ok)
    have dec := pair_two_steps_halve n m i p hi pos ok
    rw [pow_succ] at bound
    have nextBound : coeff next.2 i<(2:Int)^k := by change 2*coeff next.2 i≤coeff p.2 i at dec; omega
    rw [show 2*(k+1)=2*k+2 by omega,Function.iterate_add_apply]
    exact ih next valid nextBound

def pairSolve (n : Nat) (m : Int) (i : Nat) (p : Pair) : Pair :=
  (pairStep n m i)^[2*m.natAbs.size] p

theorem pair_solve_clears (n : Nat) (m : Int) (i : Nat) (p : Pair) (hi : i<n) (pos : 0<m)
    (ok : PairBound n m p) : coeff (pairSolve n m i p).2 i=0 := by
  have bound := (bounded_coeff n m p.2 ok.2 i hi).2
  have size := Nat.lt_size_self m.natAbs
  have cast : (m.natAbs:Int)=m := Int.natAbs_of_nonneg pos.le
  have large : m<(2:Int)^m.natAbs.size := by
    rw [←cast]
    exact_mod_cast size
  exact pair_iterate_clears n m i p m.natAbs.size hi pos ok (bound.trans large)

#print axioms norm_exact
#print axioms sub_exact
#print axioms pair_exact
#print axioms pair_two_steps_halve
#print axioms pair_iterate_exact
#print axioms pair_iterate_zero
#print axioms pair_solve_clears

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular



