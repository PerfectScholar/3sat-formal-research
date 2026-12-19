import ResidualImplicationSyndromeLeafHistory
import ResidualImplicationSyndromeLeafBatchReplay

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query)
open Batch.Replay (small dependent otherLeaf)

set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

def three : List Query := [small,dependent,otherLeaf]

#guard (Batch.solve 0 three).isNone
#guard retired (Batch.port three dependent) (Batch.port (first 0 three) dependent) == [0,1]
#guard solve 0 three == some true

#guard (report 0 dependent [1]).isNone
#guard (recover 0 dependent [1] [1]).isNone
#guard recover 0 dependent [1] [0,1] == some (true,[])
#guard trial 0 dependent [2] 0 == some (true,[(2,true)])

def forced : Query := attach dependent [(5,true)]

#guard (report 0 forced [5]).isNone
#guard recover 0 forced [5] [0,5] == some (true,[(5,true)])
#guard trial 0 (attach dependent [(2,false)]) [1] 0 == some (false,[])

def raw : List (CNF Nat) :=
  [small.2,AffineCertificate.rows (0,1,2,false) ++ dependent.2,otherLeaf.2]

#guard (Batch.solveWith 0 raw.flatten raw).isNone
#guard solveWith 0 raw.flatten raw.reverse == some true
#guard (solveWith 0 [] raw).isNone

def shifted : Query :=
  ([⟨[4,5,6],false⟩], [[(4,true),(5,true)],[(4,false),(6,true)]])

def shiftedLeaf : Query := ([],[[(4,true),(7,true)]])

def twoNeeds : Query := Partition.pack [dependent,shifted]

#guard (solve 0 [small,twoNeeds,shiftedLeaf]).isNone
#guard Partition.solve 0 (pin (pin twoNeeds 0 false) 4 false) == some true

#eval (Batch.solve 0 three, solve 0 three, recover 0 dependent [1] [0,1],
  recover 0 dependent [2] [0,2], solve 0 [small,twoNeeds,shiftedLeaf])

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Replay
