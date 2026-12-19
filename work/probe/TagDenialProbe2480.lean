import ResidualNAEQuadraticSignedBalancePrivateSpectrumTagDenial
open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum
open Direction (TallyRow TallyState)
def r0 : TallyRow := ([(0,3),(1,2),(2,4),(3,3)],[-6,-4,-2,0,4,12])
def r1 : TallyRow := ([(0,3),(1,3),(2,4),(3,2)],[-6,-2,0,2,6])
def r2 : TallyRow := ([(0,3),(1,4),(2,1),(3,3)],[-11,-5,-3,-1,1,5,11])
def r3 : TallyRow := ([(0,2),(1,3),(2,4),(3,4)],[-5,-3,3,9])
def ex : TallyState := ([],[r0,r1,r2,r3])
#eval (TagClosure.reports 13 ex).map (fun p => p.2.2)
#eval TallyShadow.shadow 13 ex
#eval TagClosure.offers [] (TagClosure.reports 13 ex)
#eval TagClosure.solve 13 ex
#eval (TagDenial.query [] (TagClosure.reports 13 ex)).2
#eval TagDenial.binaryCheck [] (TagClosure.reports 13 ex)
#eval TagDenial.solve 13 ex

