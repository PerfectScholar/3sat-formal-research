import ResidualImplicationSyndromePartitionSolve

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.Partition.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query)
open BinaryFrameMonomials.SharedProjection (trim)

set_option maxRecDepth 15000
set_option maxHeartbeats 2200000

def label (i : Nat) := 2^60 + i

def phases : XORSAT.System :=
  [⟨[label 0,label 1,label 2],false⟩,⟨[label 3,label 4,label 5],false⟩]

def localClauses : CNF Nat :=
  [[(label 0,true),(label 1,true)],[(label 0,true),(label 2,true)],
   [(label 3,true),(label 4,true)],[(label 3,true),(label 5,true)]]

def frame (sign : Bool) : CNF Nat :=
  localClauses ++ [[(label 0,true),(label 6,true)],[(label 3,true),(label 6,sign)]]

def loose : Query := (phases,frame true)

def coupled : Query := (phases,frame false)

def source : CNF Nat :=
  ([(label 0,label 1,label 2,false),(label 3,label 4,label 5,false)] :
    List AffineCertificate.Gate).flatMap AffineCertificate.rows ++ frame true

#guard (layout loose).length == 1
#guard ((layout (trim loose)).map (fun p => p.1.length)) == [1,1]
#guard ((layout (trim coupled)).map (fun p => p.1.length)) == [2]

def crossing : Clause Nat := [(label 0,true),(label 3,true)]

#guard !(trim loose).2.contains crossing
#guard (trim coupled).2.contains crossing

def retainedRanks (q : Query) : List Nat :=
  (layout (trim q)).map fun p =>
    (AffineRelativeBasis.select (AffineFrameConsequences.hull p.2)
      (AffineRelativeBasis.project p).1).length

#guard retainedRanks loose == [1,1]
#guard retainedRanks coupled == [2]

#guard (SharedFrame.solveRank 1 loose).isNone
#guard run 1 loose == some true
#guard (run 1 coupled).isNone

#guard decideCNF 1 source == some true
#guard run 1 ([⟨[],true⟩],[]) == some false
#guard run 1 ([],[[]]) == some false

#eval ((layout loose).length, (layout (trim loose)).map (fun p => p.1.length),
  retainedRanks coupled, SharedFrame.solveRank 1 loose,
  run 1 loose, run 1 coupled)

end CanonicalResidual.ImplicationSyndrome.SharedFrame.Partition.Replay
