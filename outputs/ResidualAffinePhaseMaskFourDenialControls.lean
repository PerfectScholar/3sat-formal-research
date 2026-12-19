import ResidualAffinePhaseMaskFourDenialSolve
import ResidualAffinePhaseMaskThreeDenialControls

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.FourDenial.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open SharedAffineDenialReplay (build)
open ThreeDenial.Controls (withNames quadrants separateBudget)

set_option maxRecDepth 18000
set_option maxHeartbeats 13000000

def overlap : CNF Nat :=
  [[(1,true),(2,true)],[(1,true),(2,false)],[(1,false),(2,true)],[(1,false),(3,true)]]

theorem quarters_recover :
    ThreeDenial.detects (withNames ([],quadrants)) = false ∧ detects (withNames ([],quadrants)) = true :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem overlaps_fail :
    overlap.map (fun c => (AffineRelativeBasis.select [] (AffineClauseVolume.deny c)).length) = [2,2,2,2] ∧
      detects (withNames ([],overlap)) = false ∧ overlap.Satisfiable := by
  exact ⟨by decide +kernel,by decide +kernel,⟨fun _ => true,by decide +kernel⟩⟩

theorem cached_pair_difference :
    (edges (build (withNames ([],quadrants)).1,quadrants)).length = 12 ∧
    (edges (build (withNames ([],overlap)).1,overlap)).length = 10 :=
  ⟨by decide +kernel,by decide +kernel⟩

def mixed : CNF Nat :=
  [[(1,true)],[(1,false),(2,true)],[(1,false),(2,false),(3,true)],[(1,false),(2,false),(3,false)]]

theorem half_branch_recovers :
    mixed.map (fun c => (AffineRelativeBasis.select [] (AffineClauseVolume.deny c)).length) = [1,2,3,3] ∧
      ThreeDenial.detects (withNames ([],mixed)) = false ∧ detects (withNames ([],mixed)) = true :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem rejects_separate_budget : detects (withNames ([],separateBudget)) = false := by decide +kernel

def target : Row := [(1,true)]
def lowLeft : Row := [(2,true),(3,true)]
def highLeft : Row := [(2,true),(3,false)]
def lowRight : Row := [(2,false),(3,true)]
def highRight : Row := [(4,false),(3,false)]
def extra : Row := [(4,true),(5,true),(6,true)]

def counted : Query :=
  ([⟨[1,2,4],false⟩,⟨[1,3,5],false⟩],[target,lowLeft,highLeft,lowRight,highRight,extra])

theorem old_sweep_keeps_target :
    ThreeDenial.contract counted = (counted.1,[target,lowLeft,lowRight,highRight,extra]) := by decide +kernel

theorem new_sweep_removes_target :
    contract counted = (counted.1,[lowLeft,highLeft,lowRight,highRight,extra]) := by decide +kernel

theorem shared_four_restores_counting :
    AffineClauseVolume.BoundedOverlap.solve (ThreeDenial.contract counted) = none ∧
      AffineClauseVolume.BoundedOverlap.solve (contract counted) = some true := by
  rw [old_sweep_keeps_target,new_sweep_removes_target]
  exact ⟨by decide +kernel,by decide +kernel⟩

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.FourDenial.Controls
