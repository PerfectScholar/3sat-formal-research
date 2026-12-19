import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityDyadicClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic

open Cslib Cslib.Logic.PL Cslib.Complexity
open scoped BigOperators
set_option maxHeartbeats 1800000

/-- Odd multiples of a derived modular row retain its residue after the dyadic part is cancelled. -/
theorem board_divided_odd_relation (n k j : Nat) (rs : Rows) (r : Row) (scale : Row→Int)
    (oddFactor : Int) (odd : oddFactor%2=1) (small : j<k)
    (rowEq : ∀ z,(rs.map fun p=>scale p*value n p z).sum=modulus j*(oddFactor*value n r z))
    (rhsEq : (rs.map fun p=>scale p*p.2).sum=modulus j*(oddFactor*r.2))
    (a : Nat→Bool) (fit : (board n k rs).Holds a) : (equation n r).Holds a := by
  obtain ⟨z,matchZ,live⟩ := (board_exact n k rs a).mp fit
  have h : Int.ModEq (modulus k) ((rs.map fun p=>scale p*value n p z).sum)
    ((rs.map fun p=>scale p*p.2).sum) :=
    Int.ModEq.listSum_map (fun p pm=>(live p pm).mul_left (scale p))
  rw [rowEq z,rhsEq] at h
  have powDvd : modulus j*2∣modulus k := by
    have pos : 0<k-j := by omega
    have eq : j+(k-j)=k := by omega
    have factor : modulus k=modulus j*modulus (k-j) := by
      unfold modulus
      rw [←pow_add,eq]
    rw [factor]
    exact mul_dvd_mul_left _ (two_dvd_modulus (k-j) pos)
  have residue := h.of_dvd powDvd
  have cancel : Int.ModEq 2 (oddFactor*value n r z) (oddFactor*r.2) :=
    Int.ModEq.mul_left_cancel' (modulus_positive j).ne' residue
  exact (equation_exact n r z a matchZ).mpr (odd_cancel _ _ _ odd 1 cancel)

theorem board_precision_monotone (n k l : Nat) (rs : Rows) (le : k≤l) (a : Nat→Bool)
    (fit : (board n l rs).Holds a) : (board n k rs).Holds a := by
  obtain ⟨z,matchZ,live⟩ := (board_exact n l rs a).mp fit
  have dvd : modulus k∣modulus l := by
    refine ⟨modulus (l-k),?_⟩
    unfold modulus
    rw [←pow_add,Nat.add_sub_of_le le]
  exact (board_exact n k rs a).mpr ⟨z,matchZ,fun r rm=>(live r rm).of_dvd dvd⟩

def delayedRow (k : Nat) : Row := ([modulus k],modulus k)

theorem delayed_precision (k : Nat) (a : Nat→Bool) :
    (board 1 k [delayedRow k]).Holds a := by
  apply (board_exact 1 k _ a).mpr
  refine ⟨fun i=>PrimitiveModFour.truth (a i),fun _=>Int.ModEq.rfl,?_⟩
  intro r rm
  obtain rfl := List.mem_singleton.mp rm
  change Int.ModEq (modulus k) (value 1 (delayedRow k) (fun i=>PrimitiveModFour.truth (a i))) (modulus k)
  simp only [value,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,coeff,delayedRow,List.getD_cons_zero]
  apply Int.modEq_iff_dvd.mpr
  exact ⟨1-PrimitiveModFour.truth (a 0),by ring⟩

theorem delayed_next_precision (k : Nat) (a : Nat→Bool) :
    (board 1 (k+1) [delayedRow k]).Holds a↔a 0=true := by
  constructor
  · intro h
    obtain ⟨z,matchZ,fit⟩ := (board_exact 1 (k+1) _ a).mp h
    have row := fit (delayedRow k) List.mem_cons_self
    have form : value 1 (delayedRow k) z=modulus k*z 0 := by
      simp [value,coeff,delayedRow]
    unfold Holds at row
    rw [form,modulus_succ,mul_comm (2:Int)] at row
    have unit : Int.ModEq 2 (z 0) 1 :=
      Int.ModEq.mul_left_cancel' (modulus_positive k).ne' (by simpa [delayedRow] using row)
    have parity := (matchZ 0).symm.trans unit
    cases eq : a 0 <;> simp [eq,PrimitiveModFour.truth,Int.ModEq] at parity ⊢
  · intro h
    apply (board_exact 1 (k+1) _ a).mpr
    refine ⟨fun i=>PrimitiveModFour.truth (a i),fun _=>Int.ModEq.rfl,?_⟩
    intro r rm
    obtain rfl := List.mem_singleton.mp rm
    simp [Holds,value,coeff,delayedRow,PrimitiveModFour.truth,h]

#print axioms board_precision_monotone
#print axioms delayed_precision
#print axioms delayed_next_precision

#print axioms board_divided_odd_relation

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic




