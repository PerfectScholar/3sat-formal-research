import ResidualImplicationSyndromeHistoryScaffold
import ResidualImplicationSyndromeLeafHistoryComponentsReplay

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query)
open Batch.Replay (small dependent)
open Components.Replay (twoNeeds linked shiftedLeaf)

namespace Prior
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.SharedScaffold
  (attempt)
end Prior

set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

def withLeaves : Query := Partition.pack [small,linked,shiftedLeaf]

#guard (Components.solve 0 [small,linked,shiftedLeaf]).isNone
#guard attempt 0 withLeaves == some true

def positive : Query := (twoNeeds.1,twoNeeds.2 ++ [[(1,true),(5,true)]])

#guard (Sites.layout positive).1.length == 2
#guard (Sites.layout positive).2 == [[(1,true),(5,true)]]
#guard (Components.factor 0 dependent [1] []).isNone
#guard Components.factor 0 dependent [1] [0,1,2] == some (true,[])
#guard (Prior.attempt 0 4 positive).isNone
#guard attempt 0 positive == some true

def conflicting : Query := (twoNeeds.1,twoNeeds.2 ++ [[(2,false),(6,false)]])

#guard TwoSAT.solve (Sites.layout conflicting).2
#guard attempt 0 conflicting == some false
#guard ((compile 0 conflicting).getD []).contains [(2,true)]
#guard ((compile 0 conflicting).getD []).contains [(6,true)]

def raw (q : Query) : CNF Nat :=
  AffineCertificate.rows (0,1,2,false) ++ AffineCertificate.rows (4,5,6,false) ++ q.2

#guard decideCNF 0 (raw positive) == some true
#guard decideCNF 0 (raw conflicting) == some false

def wider : Query := (positive.1,positive.2 ++ [[(2,true),(9,true)]])

#guard (attempt 0 wider).isNone

#eval ((Sites.layout positive).2, Prior.attempt 0 4 positive, attempt 0 positive,
  compile 0 conflicting, attempt 0 conflicting, attempt 0 wider)

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Replay
