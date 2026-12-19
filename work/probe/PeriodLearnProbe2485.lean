import ResidualNAEQuadraticSignedBalancePrivateSpectrumPeriodLearnClosure
import ResidualNAEQuadraticSignedBalancePrivateSpectrumPeriodControls
open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period
open Learn
open CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.Controls (hiddenPeriod broken nae)
#eval close 15 hiddenPeriod
#eval close 15 broken
#eval close 3 nae
#eval generators (display hiddenPeriod (close 15 hiddenPeriod))
#eval badMask 15 hiddenPeriod (close 15 hiddenPeriod)


