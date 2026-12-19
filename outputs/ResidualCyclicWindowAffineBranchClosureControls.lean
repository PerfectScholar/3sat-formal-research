import ResidualCyclicWindowAffineBranchClosureSolver
import ResidualCyclicWindowAffineTwoBitContractionControls
import ResidualCyclicWindowAffineLeafContractionControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.BranchClosure.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open TwoBitContraction.Controls (exterior)
open Marginal.Controls (threeDirections)

set_option maxHeartbeats 6500000
set_option maxRecDepth 17500

def outer : List Nat := [8,9,10]
def middle : List Nat := [2,3,4,5]

def relay (bad : Bool) : State :=
  ([⟨[2,8],false⟩,⟨[3,10],false⟩,⟨[0,4],false⟩,⟨[1,5],false⟩],
    exterior bad ++
      [[(2,false),(3,false)],[(2,false),(4,true)],[(3,false),(5,true)],
       [(8,true),(9,true)],[(9,false),(10,true)]])

def traceAt (s : State) (n : Nat) : Stage :=
  (List.replicate n ()).foldl (fun p _ => tick 0 (names s) p) (start s)

theorem initial_rank_four (bad : Bool) :
    (CutStream.cutRows (relay bad).1 middle).length = 4 ∧
      (CutStream.cutRows (relay bad).1 outer).length = 2 := by
  cases bad <;> decide +kernel

theorem after_outer_rank_two (bad : Bool) :
    (CutStream.cutRows (traceAt (relay bad) 1).1.1 middle).length = 2 := by
  cases bad <;> decide +kernel

theorem relay_counts (bad : Bool) :
    ([0,1,2,3].map fun n => (traceAt (relay bad) n).1.2.length) = [8,7,4,0] := by
  cases bad <;> decide +kernel

theorem relay_prior_unknown (bad : Bool) : TwoBitContraction.solveResidual 0 (relay bad) = none := by
  cases bad <;> decide +kernel

theorem relay_answer (bad : Bool) : BranchClosure.solveResidual 0 (relay bad) = some (!bad) := by
  cases bad <;> decide +kernel

theorem rank_three_stationary :
    (run 0 threeDirections).1.2 = threeDirections.2 ∧
      BranchClosure.solveResidual 0 threeDirections = none := by
  decide +kernel

#print axioms initial_rank_four
#print axioms after_outer_rank_two
#print axioms relay_counts
#print axioms relay_prior_unknown
#print axioms relay_answer
#print axioms rank_three_stationary

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.BranchClosure.Controls
