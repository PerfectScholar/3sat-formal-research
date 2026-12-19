import ResidualNAEQuadraticSignedBalancePrivateSpectrumBundlePairNative
import ResidualNAEQuadraticSignedBalancePrivateSpectrumBundleControls
import ResidualNAEQuadraticSignedBalancePrivateSpectrumTallyBankControls

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Bundle.Pair.Controls

open Direction (TallyState)
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

def input : TallyState := ([],Bundle.Controls.pair)

theorem automatic_group : choose 4 input=some ([],[(Bundle.Controls.hiddenAxis,[0])]) := by decide +kernel

def pinned : TallyState := ([⟨[0],true⟩],Bundle.Controls.pair)

theorem preserves_external_pin : choose 4 pinned=some ([⟨[0],true⟩],[(Bundle.Controls.publicAxis,[0])]) := by decide +kernel

theorem detects_conflict : choose 4 ([],Bundle.Controls.conflict)=some ([],[(Bundle.Controls.hiddenAxis,[])]) := by decide +kernel

theorem rejects_four_directions : choose 4 ([],Bundle.Controls.escaped)=none := by decide +kernel

theorem odd_pair_cycle_remains : choose 4 TallyBank.Controls.cycle=none := by decide +kernel

#print axioms automatic_group
#print axioms preserves_external_pin
#print axioms detects_conflict
#print axioms rejects_four_directions
#print axioms odd_pair_cycle_remains

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Bundle.Pair.Controls
