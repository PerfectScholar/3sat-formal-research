import ResidualJointBoundaryUnateFourJointClosureNative

namespace CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour.PrivateSplits.PairScan.JointClosure.Controls

open Cslib.Logic.PL
open ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed.Trace (earlyResidual)

set_option maxHeartbeats 4700000
set_option maxRecDepth 16500

def crossedWings : CNF Nat :=
  [[(10,true),(0,true),(4,true)],[(10,false),(1,false),(5,false)],
   [(11,true),(0,true),(6,false)],[(11,false),(1,false),(7,true)]]

def heldWings : CNF Nat := crossedWings ++ [[(0,true)],[(4,true)],[(6,false)]]

theorem cross_first_round_source :
    IncidenceSaturated.Relative.reduce crossedWings = none ∧ (preferBatch crossedWings).isSome = true := by
  decide +kernel

theorem cross_exposes_relative :
    (IncidenceSaturated.Relative.reduce (step crossedWings)).isSome = true ∧
    (IncidenceSaturated.Relative.reduce (step^[2] crossedWings)).isSome = true := by
  decide +kernel

theorem cross_count_trace :
    crossedWings.distinctVars.length = 8 ∧ (step crossedWings).distinctVars.length = 7 ∧
    (step^[2] crossedWings).distinctVars.length = 5 ∧ (close crossedWings).distinctVars.length = 3 := by
  decide +kernel

theorem held_first_round_source :
    IncidenceSaturated.Relative.reduce heldWings = none ∧ (preferBatch heldWings).isSome = true := by
  decide +kernel

theorem holding_breaks_followup :
    next (step heldWings) = none ∧ close heldWings = step heldWings ∧
      (close heldWings).distinctVars.length = 7 := by
  decide +kernel

theorem isolated_clause_is_a_joint_fixed_point :
    close crossedWings = [[(12,false),(6,false),(7,true)]] ∧ next (close crossedWings) = none := by
  decide +kernel

def balancedWings : CNF Nat := crossedWings ++
  [[(0,false),(1,true),(20,true)],[(4,false),(5,true),(20,false)],[(6,true),(7,false),(20,true)]]

theorem balanced_source_reaches_product :
    IncidenceSaturated.Relative.reduce (earlyResidual balancedWings) = none ∧
      (preferBatch (earlyResidual balancedWings)).isSome = true := by
  decide +kernel

theorem balanced_source_eliminates_all : sourceClose balancedWings = [] := by
  decide +kernel

theorem balanced_source_finishes : attemptFinish balancedWings = some true := by
  rw [attemptFinish,balanced_source_eliminates_all]
  decide +kernel

end CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour.PrivateSplits.PairScan.JointClosure.Controls
