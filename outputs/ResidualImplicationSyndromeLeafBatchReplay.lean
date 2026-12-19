import ResidualImplicationSyndromeLeafBatchNative
import ResidualImplicationSyndromeLeafMessagesReplay

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.Batch.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query)

set_option maxRecDepth 15500
set_option maxHeartbeats 3200000

def small : Query := ([],[[(0,true),(3,true)]])

def dependent : Query :=
  ([⟨[0,1,2],false⟩], [[(0,true),(1,true)],[(0,false),(2,true)]])

def rank (q : Query) : Nat :=
  (AffineRelativeBasis.select (AffineFrameConsequences.hull q.2) (AffineRelativeBasis.project q).1).length

theorem forgetting_port_changes_rank :
    rank dependent = 1 ∧ rank (pin dependent 0 false) = 0 ∧ rank (pin dependent 0 true) = 0 := by
  decide +kernel

theorem ready_first_choice_can_stall :
    report 0 small [0] = some (true,[]) ∧
      report 0 dependent [0] = some (true,[]) ∧
      report 0 dependent [] = none ∧
      LeafMessages.decide 0 [small,dependent] = none ∧
      LeafMessages.decide 0 [dependent,small] = some true := by
  decide +kernel

#guard solve 0 [small,dependent] == some true
#guard solve 0 [dependent,small] == some true
#guard solve 0 [small,small,dependent] == some true
#guard (survey 0 [small,small,dependent]).length == 2

def otherLeaf : Query := ([],[[(1,true),(4,true)]])

theorem batch_can_hide_a_second_cut :
    port [small,dependent,otherLeaf] dependent = [0,1] ∧
      inspect 0 [small,dependent,otherLeaf] dependent = none ∧
      solve 0 [small,dependent,otherLeaf] = none ∧
      LeafMessages.decide 0 [otherLeaf,dependent,small] = some true := by
  decide +kernel

def raw : List (CNF Nat) :=
  [small.2,AffineCertificate.rows (0,1,2,false) ++ dependent.2]

#guard solveWith 0 raw.flatten raw == some true
#guard solveWith 0 raw.flatten raw.reverse == some true
#guard (solveWith 0 [] raw).isNone

def star (bad : Bool) : List Query :=
  [LeafMessages.Replay.center,LeafMessages.Replay.leaf 0 false,
    LeafMessages.Replay.leaf 1 false,LeafMessages.Replay.leaf 2 bad]

#guard (LeafMessages.decide 1 (star false)).isNone
#guard solve 1 (star false) == some true
#guard solve 1 (star true) == some false

#eval (report 0 dependent [0],report 0 dependent [],
  LeafMessages.decide 0 [small,dependent],LeafMessages.decide 0 [dependent,small], solve 0 [small,dependent],
  solve 1 (star false), solve 1 (star true))

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.Batch.Replay
