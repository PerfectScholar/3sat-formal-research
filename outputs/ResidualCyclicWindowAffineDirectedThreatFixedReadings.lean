import ResidualCyclicWindowAffineDirectedThreatFixed
import ResidualCyclicWindowAffineDirectedThreatClosureControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.Fixed.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open PortSymmetry (translate)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.SourceEnvelope.Controls (focus)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.Controls (escape)

set_option maxRecDepth 15000
set_option maxHeartbeats 4500000

def rightDenial (v : Nat) : Clause Nat := [(3,true),(v,false)]

theorem learn_right_six : rightDenial 6 ∈ learned escape focus := by
  exact List.mem_filter.mpr ⟨by decide +kernel,by decide +kernel⟩

theorem learn_right_seven : rightDenial 7 ∈ learned escape focus := by
  exact List.mem_filter.mpr ⟨by decide +kernel,by decide +kernel⟩

theorem learn_right_eight : rightDenial 8 ∈ learned escape focus := by
  exact List.mem_filter.mpr ⟨by decide +kernel,by decide +kernel⟩

#print axioms learn_right_six
#print axioms learn_right_seven
#print axioms learn_right_eight

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.Fixed.Controls
