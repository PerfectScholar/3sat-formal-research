import ResidualAffineObservationRankSharedStackBridge
open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne
set_option maxRecDepth 24000
set_option maxHeartbeats 0
def inputs : List (String × CNF Nat) :=
  [("posUnit", [[(0,true)]]), ("negUnit", [[(0,false)]]), ("posBinary", [[(0,true),(1,true)]]),
   ("posTernary", [[(0,true),(1,true),(2,true)]]), ("oppositeUnits", [[(0,true)],[(0,false)]]),
   ("mixedSame", [[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)]]),
   ("link", [[(0,false),(1,true)],[(1,false),(2,true)],[(2,false),(0,true)]])]
def encode (f : CNF Nat) := let q := SharedStack.query f; (q.1.map fun e => (e.vars,e.rhs),q.2)
#eval inputs.map (fun (label,f) => (label,encode f))