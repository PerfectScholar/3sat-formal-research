import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityDyadicFeedbackClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.ProductFeedback.Controls

open Cslib.Logic.PL Cslib.Complexity
set_option maxHeartbeats 16000000
set_option maxRecDepth 35000

def oddGap : System := [[(0,3),(1,-6),(2,3),(3,3),(4,3),(5,2)]]

theorem odd_gap_fixed : step oddGap (Precision.initial oddGap)=some (Precision.initial oddGap) := by decide +kernel

theorem odd_gap_close : close oddGap=some (Precision.initial oddGap) :=
  fixed_iterate oddGap _ _ odd_gap_fixed

theorem odd_gap_consistent : XORSAT.solve (Precision.initial oddGap)=true :=
  (step_fixed_facts oddGap (Precision.initial oddGap) odd_gap_fixed).1
theorem odd_gap_dead : ¬∃ a,Satisfies oddGap a := by
  rintro ⟨a,fit⟩
  have h := fit [(0,3),(1,-6),(2,3),(3,3),(4,3),(5,2)] List.mem_cons_self
  simp [Gram.read,Gram.entryValue] at h
  cases b : a 5 <;> simp [Gram.spinVal,b] at h <;> omega

#print axioms odd_gap_fixed
#print axioms odd_gap_close
#print axioms odd_gap_consistent
#print axioms odd_gap_dead

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.ProductFeedback.Controls


