import ResidualNAEQuadraticSignedBalancePrivateSpectrumTagClosureNative
open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum
open Direction (TallyRow TallyState)
open TagClosure
def r : TallyRow := ([(0,5),(1,4),(2,6),(3,5)],[-20,-12,2,10,12])
def q : TallyRow := ([(0,1),(1,1),(2,4),(3,7)],[-3,11])
def t : TallyRow := ([(0,1),(1,2),(2,1),(3,5)],[-9,-7,-3,1,5,7])
def exampleState : TallyState := ([],[r,q,t])
#eval (reports 20 exampleState).map (fun p => p.2.2)
#eval (initial 20 exampleState).1
#eval (step (reports 20 exampleState) (initial 20 exampleState)).1
#eval (step (reports 20 exampleState) (step (reports 20 exampleState) (initial 20 exampleState))).1
#eval XORSAT.solve ((step (reports 20 exampleState) (step (reports 20 exampleState) (initial 20 exampleState))).1)
#eval JointShadow.solve 20 exampleState
#eval TagClosure.solve 20 exampleState
