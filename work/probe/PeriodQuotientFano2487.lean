import ResidualNAEQuadraticSignedBalancePrivateSpectrumPeriodQuotientBank
import ResidualNAEQuadraticSignedBalancePrivateSpectrumCombinedControls
open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum
open CanonicalResidual.PhaseJoin
open CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection
def fanoQ := Period.QuotientBank.query [] (Period.QuotientBank.reports 2 3 Combined.Controls.fanoState)
#eval fanoQ
#eval TagBasis.compile (Readings.assemble fanoQ.1 fanoQ.2)
#eval AffineCoverSlackHull.Closure.run fanoQ

