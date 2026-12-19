import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParitySaturationClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Saturation.Controls

set_option maxHeartbeats 20000000
set_option maxRecDepth 40000

def four : System := [[(0,1),(1,1),(2,1),(3,1)]]

theorem source_no_pair : Parity.choose (names four) (initial four)=none := by decide +kernel

theorem raw_size : (names (liftSystem four)).length=7 := by decide +kernel

theorem conditioned_size : (names (quotient four (initial four))).length=4 := by decide +kernel

theorem complement_pair_merged : compare (initial four) (pairKey 0 1) (pairKey 2 3)=some false := by decide +kernel

theorem four_live : ∃ a,Satisfies four a := by
  refine ⟨fun x=>x<2,?_⟩
  intro v vm
  simp [four] at vm
  subst v
  decide

#print axioms source_no_pair
#print axioms raw_size
#print axioms conditioned_size
#print axioms complement_pair_merged
#print axioms four_live

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Saturation.Controls

