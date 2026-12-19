import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSolver
import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Controls

open Direction (TallyState)
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

theorem run_shared (k : Nat) : runSystem k shared=some true := by
  have rows : compressedCached (names shared,basis shared) shared=[[],[]] := shared_cleared.2
  simp [runSystem,runPrepared,prepare,shared_cleared.1,rows,finish,emptySystem]

theorem run_nonunit (k : Nat) : runSystem k nonunit=some false := by
  simp [runSystem,runPrepared,prepare,nonunit_rejected.1]

theorem run_zero (k : Nat) : runSystem k zeroForced=some false := by
  simp [runSystem,runPrepared,prepare,zero_rejected]

theorem run_global (k : Nat) : runSystem k globalOpposites=some true := by
  have rows : compressedCached (names globalOpposites,basis globalOpposites) globalOpposites=[[],[]] := global_cleared.2
  simp [runSystem,runPrepared,prepare,global_cleared.1,rows,finish,emptySystem]

def pinLive : TallyState := ([⟨[0],true⟩,⟨[1],false⟩],[])
def pinDead : TallyState := ([⟨[0],true⟩,⟨[0],false⟩],[])

theorem state_live : decideState 0 pinLive=some true := by decide +kernel

theorem state_dead : decideState 0 pinDead=some false := by decide +kernel

#print axioms run_shared
#print axioms run_nonunit
#print axioms run_zero
#print axioms run_global
#print axioms state_live
#print axioms state_dead

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Controls

