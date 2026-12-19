import ResidualAffineObservationRankPrivateGroupPhases

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Phases.Replay

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Query)
open PrivateGroupMass (bill directions)

set_option maxHeartbeats 11000000
set_option maxRecDepth 24000

-- The fifth denied hidden pattern is (0,x+y). At exterior (1,0,0)
-- it excludes an additional hidden pattern.
private def board (b : Bool) : Equations :=
  [⟨[2,0,8],false⟩,⟨[3,1,9],false⟩,⟨[4,0,9],false⟩,⟨[5,1,10],false⟩,
   ⟨[6,0,10],false⟩,⟨[7,1,8],b⟩,⟨[11,0],false⟩,⟨[12,1,8,9],false⟩]

private def interior : CNF Nat :=
  [[(0,true),(1,true)],[(2,true),(3,true)],[(4,true),(5,true)],[(6,true),(7,true)],[(11,true),(12,true)]]

private def frame : CNF Nat :=
  [[(8,true),(9,true),(10,true)],[(8,false),(9,false),(10,false)]]

private def query (b : Bool) : Query := (board b,interior ++ frame)

private def input (b : Bool) : Input := ((board b,[8,9,10]),interior)

theorem above_mass_one :
    bill 3 (directions (board true) [8,9,10]) interior = 10 ∧
    bill 3 (directions (board false) [8,9,10]) interior = 10 ∧
    Tight.decideBlock (input true) = none ∧ Tight.decideBlock (input false) = none := by
  decide +kernel

private def newlyExcluded : Assignment := fun v => ([1,2,3,5,7,8] : List Nat).contains v

theorem extra_clause_excludes_a_previous_repair :
    AffineRows.test (board true) newlyExcluded = true ∧
    CNF.eval newlyExcluded (interior.take 4) = true ∧ interior.eval newlyExcluded = false := by
  decide +kernel

theorem compressed_phases :
    (basis (input true)).length = 5 ∧ (tags 5 (input true)).length = 32 ∧
    decideBlock 4 (input true) = none := by
  decide +kernel

private def rejected : Assignment := fun v => v == 7
private def repaired : Assignment := fun v => ([0,2,4,6,7,11] : List Nat).contains v
private def rejectedTag : Tag := tag (input true) ((basis (input true)).map rejected)
private def repairedTag : Tag := tag (input true) ((basis (input true)).map repaired)

theorem overlapping_tags_have_different_repair_status :
    rejectedTag.2 = false ∧ repairedTag.2 = true ∧ overlaps rejectedTag repairedTag = true := by
  decide +kernel

theorem one_constant_flips_the_blocker :
    decideBlock 5 (input true) = some false ∧ decideBlock 5 (input false) = some true := by
  decide +kernel

theorem actual_offer :
    offer 5 (query true) interior = some (board true,frame) := by
  have outside : (PrivateGroupMass.remainder (query true).2 interior).distinctVars = [8,9,10] := by
    decide +kernel
  have drop : (PrivateGroupMass.dropGroup (query true) interior == (board true,frame)) = true := by
    decide +kernel
  have good : eligible 5 (query true) interior = true := by
    unfold eligible
    rw [outside]
    exact beq_iff_eq.mpr one_constant_flips_the_blocker.1
  simp [offer,good,beq_iff_eq.mp drop]

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Phases.Replay

