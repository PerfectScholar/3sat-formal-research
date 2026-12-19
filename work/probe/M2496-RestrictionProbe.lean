import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullCenteredRestrictionClosure
open CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum
open AffineHull.Centered
open Direction (TallyRow TallyState)
def loose : TallyRow := ([(0,1),(1,1)],[-2,0,2])
def first : TallyRow := ([(0,1)],[1])
def second : TallyRow := ([(1,1)],[-1])
def bank : TallyState := ([],[loose,first,second])
#eval solveCentered 0 2 bank
#eval Restriction.ask 0 (reports 2 bank) loose (-2)
#eval Restriction.ask 0 (reports 2 bank) loose 2
#eval Restriction.refine 0 2 bank
#eval Restriction.close 0 2 bank
