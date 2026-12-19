import ResidualCyclicWindowAffineDirectedCapacityBorrowedControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Controls

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

theorem opened_direct_undecided : direct openedCore = none := by
  cases outcome : direct openedCore with
  | none => rfl
  | some b =>
    have yes : b = true := (direct_exact outcome).mpr opened_core_witness
    subst b
    change decideOn (CapacityBranch.condition openedCore []) = some true at outcome
    let q := CapacityBranch.condition openedCore []
    change (if (q.2.all AffineBinaryAbsorption.binary && refutes q) = true
      then some false else none) = some true at outcome
    by_cases test : (q.2.all AffineBinaryAbsorption.binary && refutes q) = true
    · rw [ite_eq_left test] at outcome
      exact (Bool.false_ne_true (Option.some.inj outcome)).elim
    · rw [ite_eq_right test] at outcome
      cases outcome

#print axioms opened_direct_undecided

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Controls
