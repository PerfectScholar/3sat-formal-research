import ResidualImplicationSyndromeLeafHistoryComponents
import ResidualImplicationSyndromeLeafHistoryReplay

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Components.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query)
open Batch.Replay (small dependent)

set_option maxRecDepth 15000
set_option maxHeartbeats 2600000

def shifted : Query := History.Replay.shifted
def shiftedLeaf : Query := History.Replay.shiftedLeaf
def twoNeeds : Query := History.Replay.twoNeeds
def grouped : List Query := [small,twoNeeds,shiftedLeaf]

#guard (History.solve 0 grouped).isNone
#guard solve 0 grouped == some true
#guard (Partition.layout twoNeeds).length == 2
#guard (((Partition.layout twoNeeds).map (fun p => (candidates [] [0,4] p).length)).sum) == 2

def unitsOnTwo : Status := factor 0 twoNeeds [2,6] [0,4]

#guard (History.recover 0 twoNeeds [2,6] [0,4]).isNone
#guard (unitsOnTwo.map Prod.fst) == some true
#guard ((unitsOnTwo.map Prod.snd).getD []).length == 2
#guard ((unitsOnTwo.map Prod.snd).getD []).contains (2,true)
#guard ((unitsOnTwo.map Prod.snd).getD []).contains (6,true)
#guard factor 0 (Partition.pack [twoNeeds,([], [[]])]) [] [] == some (false,[])

def raw : List (CNF Nat) :=
  [small.2,AffineCertificate.rows (0,1,2,false) ++
    AffineCertificate.rows (4,5,6,false) ++ twoNeeds.2,shiftedLeaf.2]

#guard (History.solveWith 0 raw.flatten raw).isNone
#guard solveWith 0 raw.flatten raw.reverse == some true
#guard (solveWith 0 [] raw).isNone

def linked : Query := (twoNeeds.1,twoNeeds.2 ++ [[(0,true),(4,true)]])

#guard (Partition.layout linked).length == 1
#guard (solve 0 [small,linked,shiftedLeaf]).isNone

#eval ((Partition.layout twoNeeds).length,(Partition.layout linked).length,
  History.solve 0 grouped, solve 0 grouped, unitsOnTwo, solve 0 [small,linked,shiftedLeaf])

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Components.Replay
