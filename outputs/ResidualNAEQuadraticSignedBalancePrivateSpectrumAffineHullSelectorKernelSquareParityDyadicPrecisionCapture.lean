import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityDyadicPrecisionNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Precision

open Cslib Cslib.Logic.PL Cslib.Complexity
open scoped BigOperators Matrix
set_option maxHeartbeats 3000000

theorem bounded_cancel (k d : Nat) (positive : 0<d) (bound : d<2^k) (x y : Int)
    (h : Int.ModEq (modulus k) ((d:Int)*x) ((d:Int)*y)) : Int.ModEq 2 x y := by
  induction k generalizing d with
  | zero => simp at bound; omega
  | succ k ih =>
    by_cases odd : d%2=1
    · have oddZ : (d:Int)%2=1 := by exact_mod_cast odd
      exact (odd_cancel (d:Int) x y oddZ (k+1) h).of_dvd (two_dvd_modulus (k+1) (by omega))
    · let e := d/2
      have eq : d=2*e := by dsimp [e]; omega
      have positive' : 0<e := by omega
      have bound' : e<2^k := by rw [pow_succ] at bound; omega
      have h' : Int.ModEq (2*modulus k) (2*((e:Int)*x)) (2*((e:Int)*y)) := by
        rw [modulus_succ] at h
        rw [eq] at h
        push_cast at h
        simpa only [mul_assoc] using h
      exact ih e positive' bound' (Int.ModEq.mul_left_cancel' (by decide : (2:Int)≠0) h')

def rowVector (n : Nat) (r : Row) : Fin (n+1)→Int := fun j=>integerCell n r j.val

def InRowSpan (n : Nat) (rs : Rows) (r : Row) : Prop :=
  (fun j=>(rowVector n r j:ℚ))∈Submodule.span ℚ (Set.range (source n rs))

theorem scaled_value (n : Nat) (rs : Rows) (r : Row) (c : Fin rs.length→Int) (d : Int)
    (cert : ∀ j : Fin (n+1),(∑ i,c i*integerCell n rs[i.val] j.val)=d*integerCell n r j.val)
    (z : Nat→Int) : (∑ i,c i*value n rs[i.val] z)=d*value n r z := by
  unfold value
  rw [Finset.mul_sum]
  calc
    _ = ∑ i : Fin rs.length,∑ j∈Finset.range n,c i*(coeff rs[i.val] j*z j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = ∑ j∈Finset.range n,∑ i : Fin rs.length,c i*(coeff rs[i.val] j*z j) := Finset.sum_comm
    _ = ∑ j∈Finset.range n,(∑ i : Fin rs.length,c i*coeff rs[i.val] j)*z j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j jm
      have hi := Finset.mem_range.mp jm
      have eq := cert ⟨j,by omega⟩
      simp only [integerCell,hi,ite_true] at eq
      rw [eq,mul_assoc]

theorem scaled_rhs (n : Nat) (rs : Rows) (r : Row) (c : Fin rs.length→Int) (d : Int)
    (cert : ∀ j : Fin (n+1),(∑ i,c i*integerCell n rs[i.val] j.val)=d*integerCell n r j.val) :
    (∑ i,c i*rs[i.val].2)=d*r.2 := by
  have eq := cert ⟨n,by omega⟩
  simpa [integerCell] using eq

/-- One effectively bounded precision entails the parity of every integral row in the rational row span. -/
theorem complete_board_captures (n : Nat) (rs : Rows) (r : Row) (inSpan : InRowSpan n rs r)
    (a : Nat→Bool) (fit : (completeBoard n rs).Holds a) : (equation n r).Holds a := by
  obtain ⟨c,cert⟩ := integer_span_multiplier n rs (rowVector n r) inSpan
  change ∀ j : Fin (n+1),(∑ i,c i*integerCell n rs[i.val] j.val)=_ * integerCell n r j.val at cert
  obtain ⟨z,matchZ,live⟩ := (board_exact n (precision n rs) rs a).mp fit
  have congr : Int.ModEq (modulus (precision n rs)) (∑ i,c i*value n rs[i.val] z) (∑ i,c i*rs[i.val].2) :=
    Int.ModEq.sum (fun i _=>(live _ (List.getElem_mem i.isLt)).mul_left (c i))
  rw [scaled_value n rs r c _ cert z,scaled_rhs n rs r c _ cert] at congr
  have parity := bounded_cancel (precision n rs) (denominator n rs) (denominator_positive n rs)
    (Nat.lt_size_self _) _ _ congr
  exact (equation_exact n r z a matchZ).mpr parity

#print axioms bounded_cancel
#print axioms scaled_value
#print axioms scaled_rhs
#print axioms complete_board_captures

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Precision

