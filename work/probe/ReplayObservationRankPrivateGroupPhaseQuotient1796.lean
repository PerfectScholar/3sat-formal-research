import ResidualAffineObservationRankPrivateGroupPhaseQuotientSolve

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Phases.Quotient.Replay

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Query)

set_option maxHeartbeats 8500000
set_option maxRecDepth 23500

private def board (b : Bool) : Equations :=
  [⟨[2,0,8],false⟩,⟨[3,1,9],false⟩,⟨[4,0,9],false⟩,⟨[5,1,10],false⟩,
   ⟨[6,0,10],false⟩,⟨[7,1,8],b⟩,⟨[11,0],false⟩,⟨[12,1,8,9],false⟩]

private def interior : CNF Nat :=
  [[(0,true),(1,true)],[(2,true),(3,true)],[(4,true),(5,true)],[(6,true),(7,true)],[(11,true),(12,true)]]

private def frame : CNF Nat :=
  [[(8,true),(9,true),(10,true)],[(8,false),(9,false),(10,false)]]

private def query (b : Bool) : Query := (board b,interior ++ frame)
private def input (b : Bool) : Input := ((board b,[8,9,10]),interior)

private def keys (b : Bool) := marks 5 (prepare (input b))

theorem observed_compression :
    (basis (input true)).length = 5 ∧ (prepare (input true)).2.length = 3 ∧
    (keys true).length = 32 ∧ ((keys true).map Prod.fst).dedup.length = 8 ∧
    markVisits 5 (keys true) = 192 := by
  decide +kernel

private def rejected : Assignment := fun v => v == 7
private def repaired : Assignment := fun v => ([0,2,4,6,7,11] : List Nat).contains v
private def badMark := mark (prepare (input true)) ((basis (input true)).map rejected)
private def goodMark := mark (prepare (input true)) ((basis (input true)).map repaired)

theorem matched_repair :
    badMark.1 = goodMark.1 ∧ badMark.2 = false ∧ goodMark.2 = true := by
  decide +kernel

theorem both_verdicts :
    decideBlock 5 (input true) = some false ∧ decideBlock 5 (input false) = some true ∧
    decideBlock 4 (input true) = none := by
  decide +kernel

theorem actual_offer : offer 5 (query true) interior = some (board true,frame) := by
  have outside : (PrivateGroupMass.remainder (query true).2 interior).distinctVars = [8,9,10] := by
    decide +kernel
  have drop : (PrivateGroupMass.dropGroup (query true) interior == (board true,frame)) = true := by
    decide +kernel
  have good : eligible 5 (query true) interior = true := by
    unfold eligible
    rw [outside]
    exact beq_iff_eq.mpr both_verdicts.1
  simp [offer,good,beq_iff_eq.mp drop]

theorem empty_board_has_no_blocked_exterior :
    decideBlock 0 (([⟨[],true⟩],[]),[[]]) = some false := by
  decide +kernel

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Phases.Quotient.Replay

