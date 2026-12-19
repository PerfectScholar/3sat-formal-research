import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityDyadicControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Controls

open Cslib.Logic.PL Cslib.Complexity
open scoped BigOperators
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000

def spinGap : System :=
  [[(0,4),(1,0),(2,-3),(3,4),(4,0),(5,3)],[(0,0),(1,4),(2,-11),(3,4),(4,8),(5,7)]]

theorem previous_board_consistent : XORSAT.solve (Echelon.initial spinGap)=true := by decide +kernel

theorem spin_gap_compiles (a : Nat→Bool) (fit : Satisfies spinGap a) :
    ∀ r∈gap,value 6 r (fun i=>PrimitiveModFour.truth (a i))=r.2 := by
  intro r rm
  simp [gap] at rm
  rcases rm with rfl|rfl
  · have read := PrimitiveModFour.read_split a spinGap[0]
    have zero := fit spinGap[0] (List.getElem_mem (by decide))
    rw [zero] at read
    simp [spinGap,PrimitiveModFour.truthSum,PrimitiveModFour.weightSum] at read
    simp [value,coeff,Finset.sum_range_succ]
    omega
  · have read := PrimitiveModFour.read_split a spinGap[1]
    have zero := fit spinGap[1] (List.getElem_mem (by decide))
    rw [zero] at read
    simp [spinGap,PrimitiveModFour.truthSum,PrimitiveModFour.weightSum] at read
    simp [value,coeff,Finset.sum_range_succ]
    omega

theorem spin_gap_dead : ¬∃ a,Satisfies spinGap a := by
  rintro ⟨a,fit⟩
  exact gap_no_integer_model ⟨fun i=>PrimitiveModFour.truth (a i),spin_gap_compiles a fit⟩

#print axioms previous_board_consistent
#print axioms spin_gap_compiles
#print axioms spin_gap_dead

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Controls

