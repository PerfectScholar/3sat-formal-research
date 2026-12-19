import ResidualAffineObservationRankPrivateGroupTightClosure

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Tight.Replay

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineClauseVolume (Query)
open PrivateGroupMass (bill directions dropGroup)

set_option maxHeartbeats 8000000
set_option maxRecDepth 22000

/-- The four denied hidden patterns are (0,0), (x,y), (y,z), and
(z,x+b). Only the constant on one parity binding varies. -/
private def board (b : Bool) : Equations :=
  [⟨[2,0,8],false⟩,⟨[3,1,9],false⟩,⟨[4,0,9],false⟩,⟨[5,1,10],false⟩,
   ⟨[6,0,10],false⟩,⟨[7,1,8],b⟩]

private def interior : CNF Nat :=
  [[(0,true),(1,true)],[(2,true),(3,true)],[(4,true),(5,true)],[(6,true),(7,true)]]

private def frame : CNF Nat :=
  [[(8,true),(9,true),(10,true)],[(8,false),(9,false),(10,false)]]

private def query (b : Bool) : Query := (board b,interior ++ frame)

private def input (b : Bool) : Input := ((board b,[8,9,10]),interior)
private def geometry (b : Bool) : Problem := obstruction (board b) [8,9,10] interior

theorem both_tight_and_rank_two :
    isTight (input true) = true ∧ isTight (input false) = true ∧
    (Readings.reduced (geometry true)).map List.length = [2,2,2,2,2,2] ∧
    (Readings.reduced (geometry false)).map List.length = [2,2,2,2,2,2] := by
  decide +kernel

theorem matching_one_flip :
    decideBlock (input true) = some false ∧ decideBlock (input false) = some true ∧
    eligible (query true) interior = true ∧ eligible (query false) interior = false := by
  decide +kernel

theorem original_rank_one_stalls :
    PrivateGroupProjection.decideBlock (geometry true) = none ∧
    PrivateGroupProjection.decideBlock (geometry false) = none := by
  decide +kernel

theorem chosen_group_drops :
    findGroup (query true) = some interior ∧
    (step (query true)).2 = frame := by
  have chosen : (findGroup (query true) == some interior) = true := by decide +kernel
  have hit := beq_iff_eq.mp chosen
  refine ⟨hit,?_⟩
  have shape : ((dropGroup (query true) interior).2 == frame) = true := by decide +kernel
  simpa [step,hit] using beq_iff_eq.mp shape

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Tight.Replay

