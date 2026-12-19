import ResidualCyclicWindowAffineThreeBitBranchSolver
import ResidualCyclicWindowAffineBranchClosureControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.ThreeBitBranch.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open Marginal.Controls (threeDirections)
open TernaryMixedRelation (points)

set_option maxHeartbeats 7900000
set_option maxRecDepth 17500

def front : List Nat := [0,1,2]

def unprunedCount (s : State) (g : List Nat) : Option Nat :=
  (axes s.1 g).bind fun p =>
    (render g p (Encoding.admitted (replies 0 s g p))).map fun a =>
      (TwoTerminal.outsideRows s.2 g).length + a.2.length

theorem inherited_copy_would_stall :
    unprunedCount threeDirections front = some 4 ∧
      ((offer 0 threeDirections front).map fun p => (p.1.length,p.2.length)) = some (0,2) := by
  decide +kernel

theorem inherited_rank_three_decides : ThreeBitBranch.solveResidual 0 threeDirections = some true := by
  decide +kernel

def conflicting : State :=
  (threeDirections.1,
    [[(0,true),(1,true)],[(0,true),(2,true)],[(3,true),(4,true)],[(3,false)],[(5,false)],[(3,true),(5,false)]])

theorem conflicting_prior_unknown : BranchClosure.solveResidual 0 conflicting = none := by
  decide +kernel

theorem conflicting_decides : ThreeBitBranch.solveResidual 0 conflicting = some false := by
  decide +kernel

def wider : State :=
  ([⟨[0,3,7],false⟩,⟨[1,4],false⟩,⟨[2,5],false⟩],
    [[(0,true),(1,true)],[(0,true),(6,true)],[(6,false),(2,true)],[(3,true),(4,true)],[(3,true),(5,true)]])

theorem nonsingleton_reuses_three_names :
    ((axes wider.1 [0,1,2,6]).bind (outsidePorts [0,1,2,6])) = none ∧
      ((offer 0 wider [0,1,2,6]).map fun out => (out.1.length,out.2.length)) = some (3,4) := by
  decide +kernel

def allButZero : State :=
  (⟨[0,6,7],true⟩ :: threeDirections.1,
    [[(6,false),(1,true)],[(7,false),(2,true)],[(8,true)],[(8,true),(0,true)],
      [(8,true),(1,true)],[(8,true),(2,true)],[(3,true),(4,true)],[(3,true),(5,true)]])

def holeSide : List Nat := [6,1,7,2,8,0]

theorem boundary_hole_rejected :
    holeSide ∈ Marginal.layout allButZero ∧
    ((axes allButZero.1 holeSide).map fun p =>
      let r := replies 0 allButZero holeSide p
      (Encoding.complete r,Encoding.admitted r)) =
        some (true,points.filter (· != (false,false,false))) ∧
    offer 0 allButZero holeSide = none := by
  decide +kernel

theorem seven_words_need_other_names :
    ¬ TernaryMixedRelation.Representable (fun w => w != (false,false,false)) := by
  apply TernaryMixedRelation.hole_obstruction _ (p := (false,false,false)) (q := (false,true,true))
  · rfl
  · intro i
    fin_cases i <;> decide
  · rfl
  · rfl

#print axioms inherited_copy_would_stall
#print axioms inherited_rank_three_decides
#print axioms conflicting_prior_unknown
#print axioms conflicting_decides
#print axioms nonsingleton_reuses_three_names
#print axioms boundary_hole_rejected
#print axioms seven_words_need_other_names

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.ThreeBitBranch.Controls
