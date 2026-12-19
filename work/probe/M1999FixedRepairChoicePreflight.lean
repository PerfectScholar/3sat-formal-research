import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.ChoicePreflight

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Controls (restored gate pair proxy)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def repairedLeft : Plan :=
  (pair.1.1,((pair.1.2.1.1,(2,true)),pair.1.2.2))

def known : PinOracle := (GuardImplicationTable.build restored,gate)

def targets : CNF Nat := [target pair.1,target pair.2]

theorem preserves_drop_and_witness :
    target repairedLeft = target pair.1 ∧ dropped repairedLeft = dropped pair.1 ∧
      witness repairedLeft = witness pair.1 := ⟨rfl,rfl,rfl⟩

theorem choice_is_stable :
    [repairedLeft,pair.2].all (fun p =>
      [p.2.1,p.2.2].all (Cached.stable known targets (target p) (dropped p))) = true := by decide +kernel

theorem fixed_witnesses_have_an_alternative :
    together known pair.1 pair.2 = false ∧ together known repairedLeft pair.2 = true := by decide +kernel

def position := Cached.prepare known [proxy,target pair.1,target pair.2]

theorem originally_selected :
    ((Cached.propose position (target pair.1) == some pair.1) &&
     (Cached.propose position (target pair.2) == some pair.2)) = true := by decide +kernel

#print axioms preserves_drop_and_witness
#print axioms choice_is_stable
#print axioms fixed_witnesses_have_an_alternative
#print axioms originally_selected

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.ChoicePreflight
