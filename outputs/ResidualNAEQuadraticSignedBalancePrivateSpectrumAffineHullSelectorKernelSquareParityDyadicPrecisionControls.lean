import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityDyadicPrecisionSource
import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityDyadicSpinControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Precision.Controls

open Cslib.Logic.PL Cslib.Complexity
set_option maxHeartbeats 16000000
set_option maxRecDepth 30000

theorem compile_gap : compile Dyadic.Controls.spinGap=Dyadic.Controls.gap := by decide +kernel

theorem sufficient_precision : 2≤precision 6 Dyadic.Controls.gap := by decide +kernel

theorem automatic_gap_rejects : runSystem 0 Dyadic.Controls.spinGap=some false := by decide +kernel

theorem automatic_gap_dead : ¬∃ a,Satisfies Dyadic.Controls.spinGap a :=
  fun live=>Bool.false_ne_true ((run_exact 0 _ false automatic_gap_rejects).mpr live)

def liveRow : System := [[(0,1),(1,-1)]]

theorem live_consistent : XORSAT.solve (initial liveRow)=true := by decide +kernel

theorem delayed_precision_selected : precision 1 [delayedRow 6]=7 := by decide +kernel

theorem delayed_complete_board : completeBoard 1 [delayedRow 6]=[⟨[0],true⟩] := by decide +kernel

#print axioms compile_gap
#print axioms sufficient_precision
#print axioms automatic_gap_rejects
#print axioms automatic_gap_dead
#print axioms live_consistent
#print axioms delayed_precision_selected
#print axioms delayed_complete_board

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Precision.Controls


