import ResidualAffineObservationRankSharedStackBridge

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne
open AffineObservationRank.Conditioned (observationRank)
open AffineClauseVolume (Query)

set_option maxRecDepth 24000
set_option maxHeartbeats 0

def p (x : Nat) : Literal Nat := (x,true)
def n (x : Nat) : Literal Nat := (x,false)

def cases : List (String × CNF Nat) :=
  [("unit",[[p 0]]), ("binary",[[p 0,p 1]]), ("ternary",[[p 0,p 1,p 2]]),
   ("opposite_units",[[p 0],[n 0]]), ("two_positive",[[p 0,p 1,p 2],[p 0,p 1,p 3]]),
   ("triangle",[[n 0,p 1],[n 1,p 2],[n 2,p 0]]),
   ("mixed_pair",[[p 0,p 1,p 2],[n 0,n 1,n 2]])]

def report : IO Unit := do
  for (label,f) in cases do
    let q := SharedStack.query f
    let pieces := AffineObservationRank.Components.pieces q
    IO.println (label,q.1.length,q.2.length,observationRank q,pieces.map observationRank)
    let old := AffineObservationRank.Conditioned.solve 1 2 q
    IO.println ("local",label,old)
    if old.isNone then
      let cut := (AffineObservationRank.Conditioned.Shared.choose 1 q).map Prod.fst
      IO.println ("cut",label,cut)

#eval report