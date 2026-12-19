import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorEnergy
open CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum
open AffineHull.Selector
open Direction (TallyRow TallyState)
def gap : TallyRow := ([(0,1),(1,1),(2,1)],[-3,-1,3])
def affineYes : TallyState := ([⟨[0],true⟩],[])
def affineNo : TallyState := ([⟨[0],false⟩],[([(0,1)],[1])])
def repeatedNo : TallyState := ([⟨[0,0],true⟩],[])
#eval decideExact 0 ([],[gap])
#eval decideExact 2 ([],[gap])
#eval decideExact 0 affineYes
#eval decideExact 0 affineNo
#eval decideExact 0 repeatedNo
#eval decideExact 0 ([],[([(0,1)],[])])
