import ModThreeResidueReadoutsHard
import ModThreePairMasksPlanePivotBarrier

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.Replay

open ResiduePairs (State)

set_option maxHeartbeats 4000000
set_option maxRecDepth 21000

def cross : Input := ([[1,1],[1,1]],[((0,0),(1,0))])

theorem keeps_cross_while_affine_masks_fail :
    board cross = [((0,0),(1,2)),((0,2),(1,0))] ∧ solve cross = some true := by
  decide +kernel

theorem same_cross_relation : ∀ (u v : F),
    (board cross).all (fun r => (if r.1.1 == 0 then u else v) != r.1.2 ||
      (if r.2.1 == 0 then u else v) != r.2.2) =
      PlanePivot.admitted PlanePivot.Barrier.cross (u,v) := by
  decide +kernel

def shared : Input := ([[1,1],[1,1]],[((0,2),(1,1)),((0,2),(1,1))])

theorem shared_pivots_use_one_relation :
    (denials shared).length = 4 ∧ (board shared).length = 2 ∧
      ResiduePairs.choose (board shared) = some (0,0) ∧
      ResiduePairs.trim (board shared) = [] ∧ solve shared = some true := by
  decide +kernel

def binaryCore : State :=
  [((1,2),(1,2)),((2,2),(2,2)),((1,0),(2,1)),((1,1),(2,0))]

def ternaryAttach : State := ((0,0),(1,0)) :: binaryCore

def contradictoryAttach : State :=
  ((0,0),(1,0)) :: (binaryCore ++ [((1,0),(2,0)),((1,1),(2,1))])

theorem safe_residue_then_binary :
    ResiduePairs.choose ternaryAttach = some (0,1) ∧
      ResiduePairs.trim ternaryAttach = binaryCore ∧
      ResiduePairs.narrow binaryCore = true ∧ ResiduePairs.solve ternaryAttach = some true := by
  decide +kernel

theorem safe_residue_then_binary_refutation :
    ResiduePairs.trim contradictoryAttach = binaryCore ++ [((1,0),(2,0)),((1,1),(2,1))] ∧
      ResiduePairs.solve contradictoryAttach = some false := by
  decide +kernel

def fullPair : State := [((0,0),(1,0)),((0,1),(1,1)),((0,2),(1,2))]

theorem nonbinary_fixed_point :
    ResiduePairs.choose fullPair = none ∧ ResiduePairs.trim fullPair = fullPair ∧
      ResiduePairs.solve fullPair = none := by
  decide +kernel

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.Replay
