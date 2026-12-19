import ResidualImplicationSyndromeLeafMessagesRaw

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.Replay

open Cslib.Logic.PL
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def label (n : Nat) : Nat := 2^58+n

def leaf (i : Nat) (b : Bool) : Query :=
  let p := label i
  let x := label (3+2*i)
  let y := label (4+2*i)
  ([⟨[p,x,y],b⟩], [[(x,false),(y,true)],[(x,true),(y,false)],[(p,true),(x,true)]])

def center : Query := ([⟨[label 0,label 1,label 2],false⟩],[])

def branch (b : Bool) : List Query := [leaf 0 false,leaf 1 false,leaf 2 b,center]

def earlyCenter : List Query := [center,leaf 0 false,leaf 1 false,leaf 2 false]

#guard boundary center (scope ((branch false).take 3)) == [label 0,label 1,label 2]
#guard ((program (branch false)).map (fun p => (boundary p.1 p.2).length)) == [1,1,1,0]
#guard (dispatch 1 (leaf 0 false,scope ((branch false).drop 1)) []).getD (false,[]) ==
  (true,[(label 0,false)])
#guard (Partition.run 1 (Partition.pack (branch false))).isNone
#guard decide 1 (branch false) == some true
#guard decide 1 (branch true) == some false
#guard (decide 1 earlyCenter).isNone

def rawLeaf (i : Nat) (b : Bool) : CNF Nat :=
  AffineCertificate.rows (label i,label (3+2*i),label (4+2*i),b) ++ (leaf i b).2

def raw (b : Bool) : List (CNF Nat) :=
  [rawLeaf 0 false,rawLeaf 1 false,rawLeaf 2 b,
    AffineCertificate.rows (label 0,label 1,label 2,false)]

#guard decideWith 1 (raw false).flatten (raw false) == some true
#guard decideWith 1 (raw true).flatten (raw true) == some false
#guard (decideWith 1 (raw true).flatten (raw false)).isNone

#eval ((program (branch false)).map (fun p => (boundary p.1 p.2).length),
  Partition.run 1 (Partition.pack (branch false)), decide 1 (branch false),
  decide 1 (branch true), decide 1 earlyCenter)

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.Replay
