import ResidualGuardedLayerBankBranchPortVetoPathBounds
import ResidualGuardedLayerBankBranchPortVetoPathCollapse

namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair.Paths.Controls

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 4300000

def fixture (flip : Bool) : CNF Nat :=
  (select 3 (full 3)).dropLast ++ [[(0,true),(wire true 2,false),(1,flip)]]

theorem original : fixture false = select 3 (full 3) := by decide +kernel

theorem same_supports : (fixture false).map (List.map Prod.fst) =
    (fixture true).map (List.map Prod.fst) := rfl

theorem phase_answers (flip : Bool) : TwoSAT.solve (CommonPivot.branch (fixture flip) 0 false) = flip := by
  cases flip <;> decide +kernel

theorem paired_collapse (flip : Bool) : collapse (fixture flip) =
    if flip then none else some [[(0,true)]] := by
  cases flip <;> decide +kernel

theorem earlier_batch_stalls : batch (([],fixture false) : State) = ([],fixture false) := by
  rw [original]
  exact only_pairs_stall (by decide) (full_valid 3)

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair.Paths.Controls
