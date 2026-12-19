import ResidualCyclicWindowAffineZeroSeamsSolver
import ResidualCyclicWindowAffineHigherOverlayControls
import ResidualCyclicWindowAffineMarginalInterfaceControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Seam.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open TwoTerminal (Names)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open Overlay.Controls (tripleBatch tripleRows)
open Marginal.Controls (threeDirections)

set_option maxHeartbeats 4200000
set_option maxRecDepth 16500

def leftNames : Names := [0,1,2]
def middleNames : Names := [3,4,5]
def rightNames : Names := [6,7,8]

def mixedRows (bad : Bool) : Rows :=
  [⟨leftNames,bad⟩,⟨leftNames ++ middleNames,bad⟩,⟨leftNames ++ rightNames,bad⟩]

def mixedBatch (bad : Bool) : State := (mixedRows bad,(tripleBatch true bad).2)

theorem mixed_affine_exact (bad : Bool) (a : Nat → Bool) :
    (mixedBatch bad).1.Holds a ↔ (tripleBatch true bad).1.Holds a := by
  change (mixedRows bad).Holds a ↔
    AffineSystem.Holds ([⟨leftNames,bad⟩,⟨middleNames,false⟩,⟨rightNames,false⟩] : Rows) a
  simp only [mixedRows,AffineSystem.Holds,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    AffineEquation.Holds,List.map_append,List.sum_append]
  generalize (leftNames.map a).sum = x
  generalize (middleNames.map a).sum = y
  generalize (rightNames.map a).sum = z
  cases x <;> cases y <;> cases z <;> cases bad <;> decide

theorem mixed_answers_exact (bad : Bool) :
    Satisfiable (mixedBatch bad) ↔ Satisfiable (tripleBatch true bad) :=
  exists_congr fun a => (mixed_affine_exact bad a).and Iff.rfl

theorem raw_mix_connects_all (bad : Bool) :
    ((Joint.groups (frame (mixedBatch bad))).map List.length) = [9] := by
  cases bad <;> decide +kernel

theorem semantic_recovers_three (bad : Bool) :
    ((regions (mixedBatch bad)).map List.length) = [3,3,3] ∧
      ((regions (tripleBatch true bad)).map List.length) = [3,3,3] := by
  cases bad <;> decide +kernel

theorem cut_contrast (bad : Bool) :
    (CutStream.cutRows (mixedBatch bad).1 leftNames).length = 0 ∧
    (CutStream.cutRows (mixedBatch bad).1 [0,3,6]).length = 3 := by
  cases bad <;> decide +kernel

theorem coupled_remains_whole : ((regions threeDirections).map List.length) = [6] := by
  decide +kernel

theorem coupled_cuts_wide :
    (CutStream.cutRows threeDirections.1 leftNames).length = 3 ∧
    (CutStream.cutRows threeDirections.1 middleNames).length = 3 := by
  decide +kernel

#print axioms mixed_affine_exact
#print axioms mixed_answers_exact
#print axioms raw_mix_connects_all
#print axioms semantic_recovers_three
#print axioms cut_contrast
#print axioms coupled_remains_whole
#print axioms coupled_cuts_wide

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Seam.Controls
