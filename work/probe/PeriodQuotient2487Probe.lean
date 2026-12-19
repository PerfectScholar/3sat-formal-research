import ResidualNAEQuadraticSignedBalancePrivateSpectrumPeriodQuotientBank
import ResidualNAEQuadraticSignedBalancePrivateSpectrumPeriodControls
open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum
open CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.Controls (hiddenPeriod broken nae)
open Direction (TallyRow TallyState)
#eval Period.QuotientRow.compile 2 3 nae
#eval (Period.QuotientRow.compile 3 15 hiddenPeriod).map List.length
#eval (Period.QuotientRow.compile 3 15 broken).isNone
def r1 : TallyRow := ([(0,1),(1,1),(2,1)],[-1,1])
def r2 : TallyRow := ([(0,1),(2,1),(3,1)],[-1,1])
def r3 : TallyRow := ([(0,1),(3,1),(1,1)],[-1,1])
def anchor : TallyState := ([],[r1,r2,r3])
def single : TallyState := ([⟨[0,0,1,1,2,2],false⟩],[r1])
#eval CombinedJoint.step 3 anchor == anchor
#eval TagBasis.solve 3 anchor
#eval Period.QuotientBank.solve 2 3 anchor
#eval CombinedJoint.step 3 single == single
#eval TagBasis.solve 3 single
#eval Period.QuotientBank.solve 2 3 single
#eval Period.QuotientBank.ready (Period.QuotientBank.reports 2 3 Combined.Controls.fanoState)
#eval Period.QuotientBank.solve 2 3 Combined.Controls.fanoState

