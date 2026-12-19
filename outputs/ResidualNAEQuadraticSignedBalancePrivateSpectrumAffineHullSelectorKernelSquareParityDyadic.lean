import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityEchelonSolver
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.RingTheory.Coprime.Lemmas

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic

open Cslib Cslib.Logic.PL Cslib.Complexity
open scoped BigOperators
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
open Gram (Vector)
set_option maxHeartbeats 2500000

abbrev Row := List Int×Int
abbrev Rows := List Row

def modulus (k : Nat) : Int := 2^k

def coeff (r : Row) (i : Nat) : Int := r.1.getD i 0

def value (n : Nat) (r : Row) (z : Nat→Int) : Int :=
  ∑ i∈Finset.range n,coeff r i*z i

def Holds (n k : Nat) (r : Row) (z : Nat→Int) : Prop :=
  Int.ModEq (modulus k) (value n r z) r.2

def Matches (z : Nat→Int) (a : Nat→Bool) : Prop :=
  ∀ i,Int.ModEq 2 (z i) (PrimitiveModFour.truth (a i))

def vector (n : Nat) (r : Row) : Vector := (List.range n).map fun i=>(i,coeff r i)

def equation (n : Nat) (r : Row) : Eqn := TallyAffine.equation (vector n r) (r.2%2==1)

theorem modulus_positive (k : Nat) : 0<modulus k := by unfold modulus; positivity

theorem modulus_succ (k : Nat) : modulus (k+1)=2*modulus k := by simp [modulus,pow_succ,mul_comm]

theorem two_dvd_modulus (k : Nat) (pos : 0<k) : (2:Int)∣modulus k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [modulus_succ]
  exact dvd_mul_right 2 _

theorem equation_exact (n : Nat) (r : Row) (z : Nat→Int) (a : Nat→Bool) (matchZ : Matches z a) :
    (equation n r).Holds a↔Int.ModEq 2 (value n r z) r.2 := by
  have hsum : Int.ModEq 2 (value n r z) (value n r (fun i=>PrimitiveModFour.truth (a i))) :=
    Int.ModEq.sum (fun i _=>(matchZ i).mul_left (coeff r i))
  have eq : value n r (fun i=>PrimitiveModFour.truth (a i))=PrimitiveModFour.truthSum a (vector n r) := by
    unfold value PrimitiveModFour.truthSum vector
    rw [List.map_map,←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
    rfl
  rw [eq] at hsum
  unfold equation TallyAffine.equation
  rw [WidePortObstruction.ParityRow.Bank.equation_exact]
  dsimp only
  have h := TallyAffine.truth_parity (vector n r) a
  have rhs : (WidePortObstruction.ParityRow.target (r.2%2==1):Int)=r.2%2 := by
    have range : r.2%2=0∨r.2%2=1 := by omega
    rcases range with c|c <;> simp [c,WidePortObstruction.ParityRow.target]
  change _ ↔ value n r z%2=r.2%2
  change value n r z%2=(PrimitiveModFour.truthSum a (vector n r))%2 at hsum
  omega

def reduce (n k : Nat) (r : Row) : Row :=
  ((List.range n).map (fun i=>coeff r i%modulus k),r.2%modulus k)

theorem reduce_coeff (n k : Nat) (r : Row) (i : Nat) (hi : i<n) :
    coeff (reduce n k r) i=coeff r i%modulus k := by
  exact List.getD_map_range _ 0 hi

theorem reduce_exact (n k : Nat) (r : Row) (z : Nat→Int) : Holds n k (reduce n k r) z↔Holds n k r z := by
  have h : Int.ModEq (modulus k) (value n (reduce n k r) z) (value n r z) := by
    apply Int.ModEq.sum
    intro i im
    rw [reduce_coeff n k r i (Finset.mem_range.mp im)]
    exact (Int.mod_modEq _ _).mul_right _
  exact ⟨fun a=>h.symm.trans (a.trans (Int.mod_modEq _ _)),
    fun a=>h.trans (a.trans (Int.mod_modEq _ _).symm)⟩

def mixed (n i : Nat) (p r : Row) : Row :=
  ((List.range n).map (fun j=>coeff p i*coeff r j-coeff r i*coeff p j),coeff p i*r.2-coeff r i*p.2)

def clear (n k i : Nat) (p r : Row) : Row := reduce n k (mixed n i p r)

theorem mixed_coeff (n i : Nat) (p r : Row) (j : Nat) (hj : j<n) :
    coeff (mixed n i p r) j=coeff p i*coeff r j-coeff r i*coeff p j := by
  exact List.getD_map_range _ 0 hj

theorem mixed_value (n i : Nat) (p r : Row) (z : Nat→Int) :
    value n (mixed n i p r) z=coeff p i*value n r z-coeff r i*value n p z := by
  unfold value
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j jm
  rw [mixed_coeff n i p r j (Finset.mem_range.mp jm)]
  ring

theorem odd_inverse (c : Int) (odd : c%2=1) (k : Nat) :
    ∃ u : Int, Int.ModEq (modulus k) (u*c) 1 := by
  have cp : IsCoprime c (2:Int) := ⟨1,(1-c)/2,by omega⟩
  obtain ⟨u,v,eq⟩ := cp.pow_right (n:=k)
  refine ⟨u,Int.modEq_iff_dvd.mpr ⟨v,?_⟩⟩
  unfold modulus
  linarith

theorem odd_cancel (c x y : Int) (odd : c%2=1) (k : Nat)
    (h : Int.ModEq (modulus k) (c*x) (c*y)) : Int.ModEq (modulus k) x y := by
  obtain ⟨u,inv⟩ := odd_inverse c odd k
  have h' := h.mul_left u
  rw [←mul_assoc,←mul_assoc] at h'
  have l := inv.mul_right x
  have r := inv.mul_right y
  simpa using l.symm.trans (h'.trans r)

theorem clear_exact (n k i : Nat) (p r : Row) (z : Nat→Int) (odd : coeff p i%2=1)
    (base : Holds n k p z) : Holds n k (clear n k i p r) z↔Holds n k r z := by
  rw [clear,reduce_exact]
  change Int.ModEq _ (value n (mixed n i p r) z) _ ↔ _
  rw [mixed_value]
  change Int.ModEq _ (coeff p i*value n r z-coeff r i*value n p z) (coeff p i*r.2-coeff r i*p.2)↔_
  constructor
  · intro h
    have added := h.add (base.mul_left (coeff r i))
    have eq : Int.ModEq (modulus k) (coeff p i*value n r z) (coeff p i*r.2) := by
      simpa only [sub_add_cancel] using added
    exact odd_cancel _ _ _ odd k eq
  · intro h
    exact (h.mul_left (coeff p i)).sub (base.mul_left (coeff r i))

theorem clear_coeff (n k i : Nat) (p r : Row) (j : Nat) (hj : j<n) :
    coeff (clear n k i p r) j=(coeff p i*coeff r j-coeff r i*coeff p j)%modulus k := by
  rw [clear,reduce_coeff n k _ j hj,mixed_coeff n i p r j hj]

theorem update_value (n : Nat) (r : Row) (z : Nat→Int) (i : Nat) (hi : i<n) (t : Int) :
    value n r (Function.update z i t)=value n r z+coeff r i*(t-z i) := by
  unfold value
  have eq : (∑ j∈Finset.range n,coeff r j*(Function.update z i t j-z j))=coeff r i*(t-z i) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ ne
      simp [Function.update_of_ne ne]
    · intro no
      exact False.elim (no (Finset.mem_range.mpr hi))
  rw [←eq,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem repair (n k i : Nat) (_pos : 0<k) (p : Row) (z : Nat→Int) (a : Nat→Bool)
    (hi : i<n) (odd : coeff p i%2=1) (matchZ : Matches z a) (parity : (equation n p).Holds a) :
    ∃ t : Int, Matches (Function.update z i t) a∧Holds n k p (Function.update z i t) := by
  obtain ⟨u,inv⟩ := odd_inverse (coeff p i) odd k
  let d := p.2-value n p z
  let t := z i+u*d
  have dEven : (2:Int)∣d := Int.modEq_iff_dvd.mp ((equation_exact n p z a matchZ).mp parity)
  refine ⟨t,?_,?_⟩
  · intro j
    by_cases eq : j=i
    · subst j
      rw [Function.update_self]
      apply Int.ModEq.trans _ (matchZ i)
      apply Int.modEq_iff_dvd.mpr
      have h := dvd_mul_of_dvd_right dEven u
      have eq : z i-t= -(u*d) := by dsimp [t]; ring
      rw [eq]
      exact dvd_neg.mpr h
    · simpa [Function.update_of_ne eq] using matchZ j
  · unfold Holds
    rw [update_value n p z i hi t]
    have eq : coeff p i*(t-z i)= (u*coeff p i)*d := by dsimp [t]; ring
    rw [eq]
    have h := (inv.mul_right d).add_left (value n p z)
    have same : value n p z+1*d=p.2 := by dsimp [d]; ring
    rwa [same] at h

def half (n : Nat) (r : Row) : Row := ((List.range n).map fun i=>coeff r i/2,r.2/2)

theorem half_coeff (n : Nat) (r : Row) (i : Nat) (hi : i<n) :
    coeff (half n r) i=coeff r i/2 := by exact List.getD_map_range _ 0 hi

theorem half_value (n : Nat) (r : Row) (even : ∀ i<n,coeff r i%2=0) (z : Nat→Int) :
    2*value n (half n r) z=value n r z := by
  unfold value
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j jm
  have hi := Finset.mem_range.mp jm
  rw [half_coeff n r j hi,←mul_assoc]
  have eq : 2*(coeff r j/2)=coeff r j := by have h := even j hi; omega
  rw [eq]

theorem half_exact (n k : Nat) (r : Row) (z : Nat→Int) (even : ∀ i<n,coeff r i%2=0)
    (rhs : r.2%2=0) : Holds n (k+1) r z↔Holds n k (half n r) z := by
  unfold Holds
  rw [modulus_succ,←half_value n r even z]
  have eq : r.2=2*(half n r).2 := by change r.2=2*(r.2/2); omega
  conv_lhs => rw [eq]
  exact Int.ModEq.mul_left_cancel_iff' (by decide : (2:Int)≠0)

theorem odd_rhs_reject (n k : Nat) (r : Row) (pos : 0<k) (even : ∀ i<n,coeff r i%2=0)
    (odd : r.2%2=1) (z : Nat→Int) : ¬Holds n k r z := by
  intro h
  have e := h.of_dvd (two_dvd_modulus k pos)
  change value n r z%2=r.2%2 at e
  rw [←half_value n r even z,odd] at e
  omega

#print axioms equation_exact
#print axioms reduce_exact
#print axioms clear_exact
#print axioms repair
#print axioms half_exact
#print axioms odd_rhs_reject

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic




