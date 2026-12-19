import ResidualNAEQuadraticSignedBalancePrivateSpectrumTallyAffineNative
import ResidualNAEQuadraticSignedBalancePrivateSpectrumBundlePairControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyAffine.Controls

open Direction (TallyRow TallyState)
open Global (MaskState)
set_option maxHeartbeats 16000000
set_option maxRecDepth 25000

def weighted : TallyRow := ([(0,3),(1,-1),(2,2)],[-6,-2,2,6])

theorem odd_coefficients : classify 6 weighted=some ⟨[0,1],true⟩ := by decide +kernel

def nonlinear : TallyRow := ([(10,1),(11,1),(12,1)],[-1,1])
theorem retains_nonlinear : classify 4 nonlinear=none := by decide +kernel

theorem odd_cycle_unsat : solve 4 TallyBank.Controls.cycle=some false := by decide +kernel
theorem mixed_affine_conflict : solve 4 ([],TallyBank.Controls.cycle.2++[nonlinear])=some false := by decide +kernel

def oddMasks : MaskState := ([],[([(0,true),(1,true)],[1]),([(1,true),(2,true)],[1]),([(0,true),(2,true)],[1])])
def evenMasks : MaskState := ([],[([(0,true),(1,true)],[1]),([(1,true),(2,true)],[1]),([(0,true),(2,true)],[0,2])])

theorem original_mask_unsat : solveMask oddMasks=some false := by decide +kernel
theorem original_mask_sat : solveMask evenMasks=some true := by decide +kernel

theorem shared_bundle_still_separate : solve 4 Bundle.Pair.Controls.input=none := by decide +kernel

#print axioms odd_coefficients
#print axioms retains_nonlinear
#print axioms odd_cycle_unsat
#print axioms mixed_affine_conflict
#print axioms original_mask_unsat
#print axioms original_mask_sat
#print axioms shared_bundle_still_separate

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyAffine.Controls
