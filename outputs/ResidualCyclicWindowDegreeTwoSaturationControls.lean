
import ResidualCyclicWindowDegreeTwoSaturationNative
import ResidualCyclicWindowDegreeTwoBatchControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.DegreeTwoBatch

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)

set_option maxHeartbeats 6500000

private def triangle (base : Nat) : Clause Nat :=
  [(base,true),(base+1,true),(base+2,true)]

def delayed (base : Nat) : Formula :=
  [triangle base,[(base,true),(base+3,true)],[(base+1,true),(base+4,true)],[(base+2,true),(base+5,true)]]

theorem needs_another_round :
    project (delayed 0) = [triangle 0] ∧ TwoTerminal.finishBinary (project (delayed 0)) = none ∧
      settle (delayed 0) = [] ∧ settledBinary (delayed 0) = some true := by decide +kernel

theorem persistent_ternary_core :
    settle noLowDegree = noLowDegree ∧ settledBinary noLowDegree = none := by
  have fixed : project noLowDegree = noLowDegree := no_low_degree_control.2
  refine ⟨Function.iterate_fixed fixed _,?_⟩
  exact (by decide +kernel : settledBinary noLowDegree = none)

def delayedAnchors : CopyQuery :=
  presentCopies ((ScheduleAnchors.family 8).map reorder ++ delayed 16)

#eval (copyCertificate delayedAnchors,
  TwoTerminal.finishBinary (project (wireQuotient delayedAnchors)),
  degreeTwoFirst 0 delayedAnchors,settledFirst 0 delayedAnchors)

#print axioms needs_another_round
#print axioms persistent_ternary_core

end CanonicalResidual.SettledCutBarriers.CyclicWindow.DegreeTwoBatch
