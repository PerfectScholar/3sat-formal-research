import ResidualImplicationSyndromeSharedSolve

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn)

set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

def label (j : Nat) := 2^60 + j

def wire (n : Nat) : CNF Nat :=
  (List.range n).flatMap fun j =>
    [[(label j,false),(label (j+1),true)],[(label j,true),(label (j+1),false)]]

def row : Eqn := ⟨[label 0,label 2,label 4],false⟩

def rankOne : Query := ([row],wire 5)

def repeated : Query := ([row,row],wire 5)

def forced : Query := ([row],wire 5 ++ [[(label 0,true)]])

def opposite : Query :=
  ([{row with rhs := !(BinaryFrameMonomials.center (wire 5)).contains (label 0)}],wire 5)

#guard (pick 0 (prepare opposite)).isNone
#guard (pick 1 (prepare opposite)).isSome

#guard solveRaw 1 rankOne == some true
#guard (solveRaw 1 repeated).isNone
#guard solveRank 1 repeated == some true
#guard (solveRank 0 repeated).isNone
#guard solveRaw 1 forced == some false
#guard decideCNF 0 (wire 5) == some true

#eval (XORSAT.labels rankOne.1 |>.length, rankOne.2.distinctVars.length,
  pick 1 (prepare rankOne), (pick 0 (prepare opposite)).isSome,
  (pick 1 (prepare opposite)).map List.length, solveRaw 1 forced, solveRank 1 repeated,
  solveRank 0 repeated)

end CanonicalResidual.ImplicationSyndrome.SharedFrame.Replay
