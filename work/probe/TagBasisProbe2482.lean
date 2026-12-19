import ResidualNAEQuadraticSignedBalancePrivateSpectrumTagCoverControls
import ResidualAffinePhaseMaskSeedBinaryNative
import ResidualAffineBinaryPacketsSolve
open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual
def q := TagCover.query (TagCover.plan 5 TagCover.Controls.wide)
#eval (AffineRelativeBasis.project q).1
#eval SeedBinary.compile (AffineRelativeBasis.project q)
#eval SeedBinary.solve (AffineRelativeBasis.project q)

