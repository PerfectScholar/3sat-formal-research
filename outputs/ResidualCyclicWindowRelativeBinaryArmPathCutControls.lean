
import ResidualCyclicWindowRelativeBinaryArmPathCutNative
import ResidualCyclicWindowRelativeBinaryArmUniformPathControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.UniformPath.PathCut.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)

set_option maxHeartbeats 2800000
set_option maxRecDepth 13500

def entrance (rightEnd : Bool) : State :=
  (wires 1 ++ [pin 0 true, pin 1 false, pin 2 rightEnd, pin 3 false, pin 4 false, pin 5 false, pin 6 true],
    board (size 1))

def foreign : State := (pin (size 1+1) true :: (entrance false).1, (entrance false).2)

def verdicts (s : State) : List Bool :=
  (candidates (header s)).map fun (i,right) =>
    XORSAT.solve (exterior (header s) s.1 ++ cutPins (header s) i right)

theorem right_cut_only : verdicts (entrance false) = [false, true, false, false] := by
  decide +kernel

theorem both_ends_block : verdicts (entrance true) = [false, false, false, false] := by
  decide +kernel

theorem matched_outcomes : Satisfiable (entrance false) ∧ ¬ Satisfiable (entrance true) := by
  have yes : attempt (entrance false) = some true := by decide +kernel
  have no : attempt (entrance true) = some false := by decide +kernel
  exact ⟨(attempt_exact yes).mp rfl, fun h => Bool.noConfusion ((attempt_exact no).mpr h)⟩

theorem foreign_declined : attempt foreign = none := by
  decide +kernel

theorem original_examples :
    attempt (image (UniformPath.Controls.fixture true)) = some true ∧
    attempt (image (UniformPath.Controls.fixture false)) = some true ∧
    attempt (image ([[(42,true),(42,false)]] : CNF Nat)) = some false := by
  decide +kernel

#eval (attempt (entrance false), verdicts (entrance false),
  attempt (entrance true), verdicts (entrance true), attempt foreign)

#eval (attempt (image (UniformPath.Controls.fixture true)),
  attempt (image (UniformPath.Controls.fixture false)),
  attempt (image ([[(42,true),(42,false)]] : CNF Nat)))

#print axioms right_cut_only
#print axioms both_ends_block
#print axioms matched_outcomes
#print axioms foreign_declined
#print axioms original_examples

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.UniformPath.PathCut.Controls
