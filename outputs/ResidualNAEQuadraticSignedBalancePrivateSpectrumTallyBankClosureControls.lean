import ResidualNAEQuadraticSignedBalancePrivateSpectrumTallyBankClosureNative
import ResidualNAEQuadraticSignedBalancePrivateSpectrumTallyBankControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyBank.Closure.Controls

set_option maxHeartbeats 12000000
set_option maxRecDepth 25000

theorem chain_resolved : close 4 TallyBank.Controls.chain=([],[]) := by decide +kernel

theorem conflict_resolved : close 4 TallyBank.Controls.conflict=([],[([],[])]) := by decide +kernel

theorem cycle_unresolved : close 4 TallyBank.Controls.cycle=TallyBank.Controls.cycle := by decide +kernel

#print axioms chain_resolved
#print axioms conflict_resolved
#print axioms cycle_unresolved

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyBank.Closure.Controls
