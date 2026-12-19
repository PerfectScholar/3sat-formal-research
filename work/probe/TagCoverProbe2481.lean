import ResidualNAEQuadraticSignedBalancePrivateSpectrumTagCover
import ResidualNAEQuadraticSignedBalancePrivateSpectrumCombinedControls
open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum
open Direction (TallyRow TallyState)
open TagCover
def r : TallyRow := ([(0,1),(1,2)],[-1,1,3])
def q : TallyRow := ([(0,2),(1,1)],[-1,1,3])
def t : TallyRow := ([(0,3),(1,2)],[-1,1,5])
def u : TallyRow := ([(0,1),(1,3)],[-2,2,4])
def ex : TallyState := ([],[r,q,t])
def wide : TallyState := ([],[r,q,u])
#eval CombinedJoint.step 5 ex == ex
#eval (cells 5 ex).map Prod.snd
#eval covers ex.2 (cells 5 ex)
#eval TagDenial.solve 5 ex
#eval (query (plan 5 ex)).2
#eval AffineBinaryAbsorption.solveBinary (query (plan 5 ex))
#eval solve 5 ex
#eval (cells 5 wide).map Prod.snd
#eval (query (plan 5 wide)).2
#eval AffineBinaryAbsorption.solveBinary (query (plan 5 wide))
#eval solve 5 wide
#eval (cells 3 Combined.Controls.fanoState).map Prod.snd
#eval covers Combined.Controls.fanoState.2 (cells 3 Combined.Controls.fanoState)

