import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityDyadicClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Controls

open Cslib.Logic.PL Cslib.Complexity
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000

def gap : Rows := [([4,0,-3,4,0,3],4),([0,4,-11,4,8,7],6)]

theorem gap_mod_two : XORSAT.solve (board 6 1 gap)=true := by decide +kernel

theorem gap_mod_four : XORSAT.solve (board 6 2 gap)=false := by decide +kernel

theorem gap_no_integer_model : ¬∃ z,∀ r∈gap,value 6 r z=r.2 := by
  rintro ⟨z,fit⟩
  let a : Nat→Bool := fun i=>z i%2==1
  have matchZ : Matches z a := by
    intro i
    change z i%2=PrimitiveModFour.truth (a i)%2
    have h : z i%2=0∨z i%2=1 := by omega
    rcases h with h|h <;> simp [a,h,PrimitiveModFour.truth]
  have b := (board_exact 6 2 gap a).mpr ⟨z,matchZ,fun r rm=>by simp [Holds,fit r rm]⟩
  have live := (XORSAT.solve_eq_true_iff _).mpr ⟨a,b⟩
  rw [gap_mod_four] at live
  contradiction

def evenRow : Rows := [([2,4],2)]

theorem half_then_extract : board 2 2 evenRow=[⟨[0],true⟩] := by decide +kernel

theorem precision_one_empty : board 2 1 evenRow=[] := by decide +kernel

def unitRows : Rows := [([3,2],1),([1,1],0)]

theorem unit_projection : XORSAT.solve (board 2 3 unitRows)=true := by decide +kernel

#print axioms gap_mod_two
#print axioms gap_mod_four
#print axioms gap_no_integer_model
#print axioms half_then_extract
#print axioms precision_one_empty
#print axioms unit_projection

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Controls

